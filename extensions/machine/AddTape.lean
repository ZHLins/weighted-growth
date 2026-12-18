import TotalC

namespace FastLaw.TM.Add

open WG.Tape WG.Input
open WG.Bin (val bit digit carry)
local infixr:65 " ~~ " => Op.seq

/-- A finite truth table. The arguments are the left bit, right bit and
state bit. The result is the output bit and next state bit. -/
abbrev Rule := Bool → Bool → Bool → Bool × Bool

/-- Low bits are produced first. Keeping the terminal state appends one
bit even when the state is false. -/
def out (f : Rule) (keep cin : Bool) (x y : Bits) : Bits :=
  List.rec (motive := fun _ => Bits → Bool → Bits)
    (fun _ u => if keep then [u] else [])
    (fun a _ next zs u =>
      let r := f a (zs.headD false) u
      r.1 :: next zs.tail r.2) x y cin

theorem out_nil (f : Rule) (keep cin : Bool) (y : Bits) :
    out f keep cin [] y = if keep then [cin] else [] := rfl

theorem out_cons (f : Rule) (keep cin a b : Bool) (x y : Bits) :
    out f keep cin (a::x) (b::y) =
      (f a b cin).1 :: out f keep (f a b cin).2 x y := rfl

theorem out_length (f : Rule) (keep cin : Bool) (x y : Bits) :
    (out f keep cin x y).length = x.length + keep.toNat := by
  induction x generalizing cin y with
  | nil => cases keep <;> rfl
  | cons a x ih =>
    change ((f a (y.headD false) cin).1 ::
      out f keep (f a (y.headD false) cin).2 x y.tail).length = _
    rw [List.length_cons,ih,List.length_cons]
    omega

/-- The loop terminates on stack 1's delimiter. Each iteration consumes
two labelled bits and replaces the state on stack 4. -/
def cell (f : Rule) : Op :=
  .pop 1 ~~ grab 1 (fun a =>
    .pop 0 ~~ grab 0 (fun b =>
      grab 4 (fun u => insertBit 2 (f a b u).1 ~~ .push 4 (f a b u).2)))

def finish (keep : Bool) : Op :=
  .pop 0 ~~ .pop 1 ~~ grab 4 (fun u => if keep then insertBit 2 u else .skip)

/-- One fixed program for all widths. The first two reversals expose the
operands in parallel. The final reversal restores little-endian order. -/
def scan (f : Rule) (keep cin : Bool) : Op :=
  (flipP 0 2 ~~ flipP 2 1) ~~ (.push 2 false ~~ .push 4 cin) ~~
    (.loop 1 (cell f) ~~ finish keep) ~~ flipP 2 0

private def frame (x y t z : Bits) (u : Bool) : Store :=
  box (digits y ++ t) (digits x) (digits z) [] [u] [] [] []

private def result (t z : Bits) : Store :=
  box t [] (digits z) [] [] [] [] []

private theorem cell_run (f : Rule) (a b u : Bool) (x y t z : Bits) :
    Runs (cell f) (frame (a::x) (b::y) t z u)
      (frame x y t ((f a b u).1::z) (f a b u).2) 18 := by
  unfold frame cell
  simp only [digits,List.cons_append]
  refine Runs.seq (m:=16) (discard1 true) ?_
  apply grab1 (n:=13)
  refine Runs.seq (m:=11) (discard0 true) ?_
  apply grab0 (n:=8)
  apply grab4 (n:=5)
  exact ((atop2 _).seq (atop2 _)).seq (atop4 _)

private theorem finish_run (keep u : Bool) (t z : Bits) :
    Runs (finish keep) (frame [] [] t z u)
      (result t (if keep then u::z else z)) 10 := by
  unfold finish frame result
  refine Runs.seq (m:=8) (discard0 false) ?_
  refine Runs.seq (m:=6) (discard1 false) ?_
  apply grab4 (n:=3)
  cases keep
  · exact (Runs.skip _).le (by decide)
  · exact (atop2 _).seq (atop2 _)

/-- State remaining when both input words have been consumed. -/
def flag (f : Rule) (cin : Bool) (x y : Bits) : Bool :=
  List.rec (motive := fun _ => Bits → Bool → Bool) (fun _ u => u)
    (fun a _ next zs u => next zs.tail (f a (zs.headD false) u).2) x y cin

theorem flag_cons (f : Rule) (cin a b : Bool) (x y : Bits) :
    flag f cin (a::x) (b::y) = flag f (f a b cin).2 x y := rfl

theorem out_split (f : Rule) (u : Bool) (x y : Bits) (h : x.length = y.length) :
    out f true u x y = out f false u x y ++ [flag f u x y] := by
  induction x generalizing u y with
  | nil => rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      rw [out_cons,out_cons,flag_cons,ih _ _ (by simpa using h),List.cons_append]

private theorem loop_run (f : Rule) (u : Bool) (x y t z : Bits)
    (h : x.length = y.length) :
    Runs (.loop 1 (cell f)) (frame x y t z u)
      (frame [] [] t ((out f false u x y).reverse ++ z) (flag f u x y)) (19*x.length+1) := by
  induction x generalizing u y z with
  | nil =>
    cases y with
    | nil => exact Runs.stop rfl
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have recRun := ih (f a b u).2 y ((f a b u).1::z) (by simpa using h)
      rw [out_cons,flag_cons,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,show 19*(x.length+1)+1 = 18+(19*x.length+1)+1 by omega]
      exact Runs.more rfl (cell_run f a b u x y t z) recRun

private theorem core_run (f : Rule) (keep u : Bool) (x y t : Bits)
    (h : x.length = y.length) :
    Runs (.loop 1 (cell f) ~~ finish keep) (frame x y t [] u)
      (result t (out f keep u x y).reverse) (19*x.length+12) := by
  have p := loop_run f u x y t [] h
  rw [List.append_nil] at p
  have q := p.seq (finish_run keep _ _ _)
  cases keep
  · exact q
  · rw [out_split _ _ _ _ h,List.reverse_append]
    exact q

theorem scanPass (f : Rule) (keep cin : Bool) (x y : Bits) (h : x.length = y.length) :
    Pass (scan f keep cin) (digits x ++ digits y) (digits (out f keep cin x y))
      (50*(x.length+1)) := by
  intro t
  rw [initial,initial,List.append_assoc]
  have p := send02 (a:=digits y ++ t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) x
  have q := send21 (a:=digits y ++ t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) x.reverse
  rw [List.append_nil] at p
  rw [List.reverse_reverse,List.length_reverse,List.append_nil,List.append_nil] at q
  have arm : Runs (.push 2 false ~~ .push 4 cin)
      (box (digits y ++ t) (digits x) [] [] [] [] [] []) (frame x y t [] cin) 3 :=
    (atop2 false).seq (atop4 cin)
  have r := core_run f keep cin x y t h
  have s := send20 (a:=t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[])
    (out f keep cin x y).reverse
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at s
  have all := (p.seq q).seq (arm.seq (r.seq s))
  unfold scan
  apply all.le
  rw [out_length]
  have : keep.toNat ≤ 1 := by cases keep <;> decide
  omega

/-- The full-adder truth table. -/
def adder : Rule := fun a b c => (digit a b c,carry a b c)

def program (keep cin : Bool) : Op := scan adder keep cin

def sum (keep cin : Bool) (x y : Bits) : Bits := out adder keep cin x y

theorem pass (keep cin : Bool) (x y : Bits) (h : x.length = y.length) :
    Pass (program keep cin) (digits x ++ digits y) (digits (sum keep cin x y))
      (50*(x.length+1)) :=
  scanPass adder keep cin x y h

theorem length (keep cin : Bool) (x y : Bits) :
    (sum keep cin x y).length = x.length + keep.toNat :=
  out_length adder keep cin x y

theorem value (cin : Bool) (x y : Bits) (h : x.length = y.length) :
    val (sum true cin x y) = val x + val y + bit cin := by
  induction x generalizing cin y with
  | nil =>
    cases y with
    | nil => change bit cin + 2*0 = 0+0+bit cin; omega
    | cons b y => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      change val (digit a b cin :: sum true (carry a b cin) x y) = _
      rw [val,val,val,ih _ _ (by simpa using h)]
      have := WG.Bin.cell a b cin
      omega

private theorem high (x : Bits) (c : Bool) :
    val (x ++ [c]) = val x + 2^x.length * bit c := by
  induction x with
  | nil => change bit c + 2*0 = 0+2^0*bit c; ring
  | cons a x ih =>
    rw [List.cons_append,val,val,ih,List.length_cons,pow_succ]
    ring

theorem value_carry (cin : Bool) (x y : Bits) (h : x.length = y.length) :
    val (sum false cin x y) + 2^x.length * bit (flag adder cin x y) = val x + val y + bit cin := by
  have u := value cin x y h
  unfold sum at u
  rw [out_split _ _ _ _ h,high,out_length] at u
  exact u

theorem value_mod (cin : Bool) (x y : Bits) (h : x.length = y.length) :
    val (sum false cin x y) = (val x + val y + bit cin) % 2^x.length := by
  have v : val (sum false cin x y) < 2^x.length := by
    have u := WG.Bin.val_lt (sum false cin x y)
    rw [length] at u
    exact u
  exact ((Nat.div_mod_unique (by positivity : 0 < 2^x.length)).mpr
    ⟨value_carry cin x y h,v⟩).2.symm

#print axioms scanPass
#print axioms pass
#print axioms length
#print axioms value
#print axioms value_carry
#print axioms value_mod

end FastLaw.TM.Add
