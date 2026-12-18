import SmallMod

namespace FastLaw.Residue
open Hom (Mat)
open TM (Case)

namespace Four

/-- Four matrix registers. Both operands are read before updating the destination.
There are no data-dependent branches on matrices. -/
inductive Instr where
  | mul (dst i j : Fin 4)
  | copy (dst i : Fin 4)

abbrev Reg (M : Type) := Fin 4 → M
abbrev Program := List Instr

variable {M : Type} [Monoid M]

def init (x y a b : M) : Reg M := ![x,y,a,b]
def out (s : Reg M) : M × M := (s 2, s 3)

def step (s : Reg M) : Instr → Reg M
  | .mul k i j => Function.update s k (s i * s j)
  | .copy k i => Function.update s k (s i)

def run (p : Program) (s : Reg M) : Reg M := p.foldl step s

theorem run_append (p q : Program) (s : Reg M) : run (p++q) s = run q (run p s) :=
  List.foldl_append

/-- Use the common factor xyx once. Register 3 preserves the identity, which
is copied back into register 2 after its use as scratch space. -/
def pre : Program :=
  [.mul 1 0 1, .mul 1 1 0, .mul 2 0 1, .mul 1 1 0, .copy 0 2, .copy 2 3]

def flip : Program := [.mul 0 2 3, .mul 3 3 2, .copy 2 0]

def square : Program := [.mul 0 0 0, .mul 1 1 1]

def digit (b : Bool) : Program :=
  if b then [.mul 2 2 0, .mul 3 3 1] ++ square else square

def repeatP (n : ℕ) (p : Program) : Program := (List.replicate n p).flatten

theorem repeatP_succ (n : ℕ) (p : Program) :
    repeatP (n+1) p = p ++ repeatP n p := by
  rw [repeatP, List.replicate_succ, List.flatten_cons]
  rfl

theorem pre_run (x y : M) : run pre (init x y 1 1) =
    init (x * (x * y * x)) (x * y * x * x) 1 1 := by
  funext i
  fin_cases i <;> rfl

theorem flip_run (x y a b : M) : run flip (init x y a b) =
    init (a*b) y (a*b) (b*a) := by
  funext i
  fin_cases i <;> rfl

theorem digit_run (x y a b : M) (k : Bool) :
    run (digit k) (init x y a b) =
      init (x*x) (y*y) (if k then a*x else a) (if k then b*y else b) := by
  funext i
  cases k <;> fin_cases i <;> rfl

theorem prepare_run (n : ℕ) (x y : M) :
    run (repeatP n pre) (init x y 1 1) =
      let p := prepare (· * ·) n x y
      init p.1 p.2 1 1 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [repeatP_succ, run_append, pre_run, ih, prepare_next]

theorem swaps_run (n : ℕ) (x y a b : M) :
    out (run (repeatP n flip) (init x y a b)) = WG.Law.swaps (· * ·) n a b := by
  induction n generalizing x y a b with
  | zero => rfl
  | succ n ih =>
    rw [repeatP_succ, run_append, flip_run, ih, WG.Law.swaps]

/-- The tail of the program cannot observe the final two squared bases.
Only the two accumulated powers matter. -/
theorem digits_run (l : List Bool) (x y a b : M) :
    ∃ u v, run (l.flatMap digit) (init x y a b) =
      init u v (a * x ^ WG.Bin.val l) (b * y ^ WG.Bin.val l) := by
  induction l generalizing x y a b with
  | nil => exact ⟨x, y, by simp only [WG.Bin.val, pow_zero, mul_one]; rfl⟩
  | cons k l ih =>
    rw [List.flatMap_cons, run_append, digit_run]
    obtain ⟨u,v,h⟩ := ih (x*x) (y*y) (if k then a*x else a) (if k then b*y else b)
    refine ⟨u,v,h.trans ?_⟩
    rw [WG.Bin.val, pow_add, pow_add, pow_mul, pow_mul, sq, sq]
    cases k <;> simp [WG.Bin.bit, mul_assoc]

def program (d : ℕ) : Program :=
  repeatP d pre ++ (WG.Bin.digits (B d)).flatMap digit ++ repeatP d flip

theorem positive_pow (x : M) (k : ℕ) :
    WG.Law.pow (· * ·) x k = x^(k+1) := by
  induction k with
  | zero => rw [WG.Law.pow, pow_one]
  | succ k ih => rw [WG.Law.pow, ih, pow_succ x (k+1)]

theorem program_run (d : ℕ) (x y : M) :
    out (run (program d) (init x y 1 1)) = pairLaw (· * ·) d (B d - 1) x y := by
  rw [program, run_append, run_append, prepare_run]
  let p := prepare (· * ·) d x y
  obtain ⟨u,v,h⟩ := digits_run (WG.Bin.digits (B d)) p.1 p.2 1 1
  rw [WG.Bin.digits_val, one_mul, one_mul] at h
  change out (run _ (run _ (init p.1 p.2 1 1))) = _
  rw [h, swaps_run, pairLaw]
  rw [positive_pow, positive_pow, Nat.sub_add_cancel (Bpos d)]

/-- Scalar bookkeeping and the final equality test are not matrix products. -/
def weight : Instr → ℕ
  | .mul .. => 1
  | .copy .. => 0

def cost (p : Program) : ℕ := (p.map weight).sum

theorem cost_append (p q : Program) : cost (p ++ q) = cost p + cost q := by
  simp only [cost, List.map_append, List.sum_append]

theorem repeat_counts (n : ℕ) (p : Program) :
    cost (repeatP n p) = n * cost p ∧ (repeatP n p).length = n * p.length := by
  induction n with
  | zero => simp [repeatP, cost]
  | succ n ih =>
    rw [repeatP_succ, cost_append, List.length_append, ih.1, ih.2]
    simp [Nat.succ_mul, add_comm]

theorem digit_counts (l : List Bool) :
    cost (l.flatMap digit) = 2*l.length + 2*l.count true ∧
    (l.flatMap digit).length = cost (l.flatMap digit) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons k l ih =>
    rw [List.flatMap_cons, cost_append, List.length_append, ih.2, ih.1]
    cases k
    · rw [show cost (digit false) = 2 from rfl, show (digit false).length = 2 from rfl]
      simp only [List.count_cons, List.length_cons]
      simp
      omega
    · rw [show cost (digit true) = 4 from rfl, show (digit true).length = 4 from rfl]
      simp only [List.count_cons, List.length_cons]
      simp
      omega

theorem program_counts (d : ℕ) :
    cost (program d) = 6*d + 2*(B d).size + 2*(WG.Bin.digits (B d)).count true ∧
    (program d).length = cost (program d) + 3*d := by
  have digits := digit_counts (WG.Bin.digits (B d))
  simp only [program, cost_append, List.length_append, (repeat_counts d pre).1,
    (repeat_counts d flip).1, (repeat_counts d pre).2, (repeat_counts d flip).2,
    digits.2, digits.1, WG.Bin.digits_len, show cost pre = 4 from rfl,
    show cost flip = 2 from rfl, show pre.length = 6 from rfl, show flip.length = 3 from rfl]
  omega

theorem linear_counts (d : ℕ) (hd : 0 < d) :
    cost (program d) ≤ 18*d ∧ (program d).length ≤ 21*d := by
  have bits : (B d).size ≤ 3*d := Nat.size_le.mpr
    ((B_tight d hd).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have ones := List.count_le_length (a:=true) (l:=WG.Bin.digits (B d))
  rw [WG.Bin.digits_len] at ones
  obtain ⟨c,l⟩ := program_counts d
  omega

end Four

def compact {d m : ℕ} (X Y : Mat (ZMod m) d) : Mat (ZMod m) d × Mat (ZMod m) d :=
  Four.out (Four.run (Four.program d) (Four.init X Y 1 1))

def compact_bad (i : Case) (m : ℕ) (X Y : Mat (ZMod m) i.d) : Prop :=
  let p := compact X Y
  p.1 ≠ p.2

theorem compact_eq {d m : ℕ} (X Y : Mat (ZMod m) d) :
    compact X Y = (value (pair d).1 X Y, value (pair d).2 X Y) := by
  let ev := fun w => value w X Y
  have hom : ∀ u v, ev (u++v) = ev u * ev v := by simp [ev, value]
  have e := evalPairLaw (m := (· * ·)) ev hom d (B d - 1) [false] [true]
  rw [show ev [false] = X by simp [ev,value], show ev [true] = Y by simp [ev,value]] at e
  exact (Four.program_run d X Y).trans e.symm

theorem compact_bad_iff (i : Case) (m : ℕ) (X Y : Mat (ZMod m) i.d) :
    compact_bad i m X Y ↔ bad i m X Y := by
  rw [compact_bad, compact_eq]
  rfl

#print axioms Four.pre_run
#print axioms Four.flip_run
#print axioms Four.digit_run
#print axioms Four.prepare_run
#print axioms Four.swaps_run
#print axioms Four.digits_run
#print axioms Four.program_run
#print axioms Four.repeat_counts
#print axioms Four.digit_counts
#print axioms Four.program_counts
#print axioms Four.linear_counts
#print axioms compact_eq
#print axioms compact_bad_iff
end FastLaw.Residue
