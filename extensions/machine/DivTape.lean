import SubTape

namespace FastLaw.TM.Div

open WG.Tape WG.Input
open WG.Bin (val bit)
local infixr:65 " ~~ " => Op.seq

/-- Shift in one bit and discard the old high bit. The value proof below
shows that the discarded bit is zero on every reachable call. -/
def shifted (r : Bits) (b : Bool) := b :: r.dropLast

def feed (d : Bits) (p : Bits × Bits) (b : Bool) : Bits × Bits :=
  let t := shifted p.2 b
  (Sub.ok t d :: p.1, Sub.residue t d)

def divide (x d : Bits) : Bits × Bits :=
  x.reverse.foldl (feed d) ([],Sub.diff d d)

theorem shift_length (r : Bits) (b : Bool) (hr : 0 < r.length) :
    (shifted r b).length = r.length := by
  rw [shifted,List.length_cons,List.length_dropLast]
  omega

private theorem val_high (z : Bits) (c : Bool) :
    val (z ++ [c]) = val z + 2^z.length * bit c := by
  induction z with
  | nil => change bit c + 2*0 = 0+2^0*bit c; ring
  | cons a z ih =>
    rw [List.cons_append,val,val,ih,List.length_cons,pow_succ]
    ring

theorem shift_value (r : Bits) (b : Bool) (hr : 0 < r.length)
    (small : val r < 2^(r.length-1)) : val (shifted r b) = bit b + 2*val r := by
  have ne : r ≠ [] := by intro e; simp [e] at hr
  have h := val_high r.dropLast (r.getLast ne)
  rw [List.dropLast_append_getLast,List.length_dropLast] at h
  have eq : val r = val r.dropLast := by
    cases c : r.getLast ne <;> rw [c] at h <;> simp [bit] at h <;> omega
  rw [shifted,val,eq]

private theorem feed_spec (d q r z : Bits) (b : Bool) (hr : r.length = d.length)
    (hz : z.length < d.length) (lt : val r < val d)
    (eq : val r + val d * val q = val z) :
    (feed d (q,r) b).2.length = d.length ∧
    val (feed d (q,r) b).2 < val d ∧
    val (feed d (q,r) b).2 + val d * val (feed d (q,r) b).1 = val (b::z) := by
  have pos : 0 < r.length := by omega
  have sm : val r < 2^(r.length-1) := by
    apply lt_of_le_of_lt (Nat.le.intro eq)
    exact (WG.Bin.val_lt z).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have v := shift_value r b pos sm
  have k := (shift_length r b pos).trans hr
  have u : bit b ≤ 1 := by cases b <;> decide
  have diff := Sub.residue_value _ _ k
  have cmp := Sub.ok_iff _ _ k
  simp only [feed,Sub.residue_length,k,diff,val,true_and]
  by_cases le : val d ≤ val (shifted r b)
  · rw [ite_eq_left le,cmp.mpr le,show bit true = 1 from rfl]
    constructor
    · omega
    · rw [Nat.mul_add, Nat.mul_one, mul_left_comm (val d) 2]
      omega
  · have e : Sub.ok (shifted r b) d = false := by
      cases a : Sub.ok (shifted r b) d
      · rfl
      · exact (le (cmp.mp a)).elim
    rw [ite_eq_right le,e,show bit false = 0 from rfl,zero_add,mul_left_comm (val d) 2]
    constructor <;> omega

private theorem fold_spec (d xs q r z : Bits)
    (hr : r.length = d.length) (hq : q.length = z.length)
    (hz : xs.length + z.length = d.length)
    (lt : val r < val d) (eq : val r + val d * val q = val z) :
    let p := xs.foldl (feed d) (q,r)
    p.1.length = d.length ∧ p.2.length = d.length ∧ val p.2 < val d ∧
    val p.2 + val d * val p.1 = val (xs.reverse ++ z) := by
  induction xs generalizing q r z with
  | nil =>
    simp only [List.length_nil,zero_add] at hz
    exact ⟨hq.trans hz,hr,lt,eq⟩
  | cons b xs ih =>
    rw [List.length_cons] at hz
    obtain ⟨len,less,same⟩ := feed_spec d q r z b hr (by omega) lt eq
    have u := ih (feed d (q,r) b).1 (feed d (q,r) b).2 (b::z) len
      (by simp [feed,hq]) (by rw [List.length_cons]; omega) less same
    simp only [List.foldl_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact u

theorem spec (x d : Bits) (h : x.length = d.length) (hd : 0 < val d) :
    (divide x d).1.length = d.length ∧ (divide x d).2.length = d.length ∧
    val (divide x d).1 = val x / val d ∧ val (divide x d).2 = val x % val d := by
  have z : val (Sub.diff d d) = 0 := by rw [Sub.diff_value d d rfl le_rfl,Nat.sub_self]
  have s := fold_spec d x.reverse [] (Sub.diff d d) [] (Sub.diff_length d d) rfl
    (by simp [h]) (by rwa [z]) (by simp [z,val])
  rw [List.reverse_reverse,List.append_nil] at s
  obtain ⟨q,r⟩ := (Nat.div_mod_unique hd).mpr ⟨s.2.2.2,s.2.2.1⟩
  exact ⟨s.1,s.2.1,q.symm,r.symm⟩

def shift (b : Bool) : Op := Sub.unpack ~~ .pop 0 ~~ insertBit 0 b

private theorem shiftPass (r : Bits) (b : Bool) (hr : 0 < r.length) :
    Pass (shift b) (digits r) (digits (shifted r b)) (30*(r.length+1)) := by
  have ne : r ≠ [] := by intro e; simp [e] at hr
  have p := Sub.unpackPass r.dropLast (r.getLast ne)
  rw [List.dropLast_append_getLast,List.length_dropLast] at p
  intro t
  have u := p t
  rw [List.cons_append,initial] at u
  rw [initial,initial]
  rw [initial] at u
  exact (u.seq ((discard0 _).seq ((atop0 _).seq (atop0 _)))).le (by omega)

/-- A single shift, a copy of the divisor and one conditional subtraction. -/
def step (b : Bool) : Op := shift b ~~ dip clone ~~ Sub.conditional

theorem stepPass (d r : Bits) (b : Bool) (hd : 0 < d.length) (hr : r.length = d.length) :
    let u := shifted r b
    Pass (step b) (digits r ++ digits d)
      (Sub.ok u d :: (digits (Sub.residue u d) ++ digits d)) (470*(d.length+1)) := by
  intro u
  have pos : 0 < r.length := by omega
  have k : u.length = d.length := (shift_length r b pos).trans hr
  have p := (shiftPass r b pos).keep (digits d)
  have q := (clone_ok d).dipWord u
  rw [← List.append_assoc] at q
  have s := (Sub.condPass u d k).keep (digits d)
  rw [List.cons_append] at s
  exact (p.thenDo (q.thenDo s)).le (by omega)

/-- Two private stacks hold the unprocessed numerator and the quotient
bits. A shifted subprogram operates only on the data and its own scratch. -/
private theorem protectedPass {p : Op} {a b : Bits} {n : ℕ}
    (h : Pass p a b n) (t u v : Bits) :
    Runs (lift (lift p)) (box (a++t) u v [] [] [] [] []) (box (b++t) u v [] [] [] [] []) n := by
  have eq (z : Bits) : insertTape u (insertTape v (init z)) = box z u v [] [] [] [] [] := by
    funext i
    match i with
    | 0 | 1 | 2 => rfl
    | i+3 => simp [insertTape,init,put,box,Function.update]
  have a := ((h t).shift v).shift u
  rw [eq,eq] at a
  exact a

def body : Op := .pop 1 ~~ grab 1 (fun b =>
  lift (lift (step b)) ~~ grab 0 (fun c => insertBit 2 c))

private def frame (d t xs : Bits) (p : Bits × Bits) : Store :=
  box ((digits p.2 ++ digits d) ++ t) (digits xs) (digits p.1) [] [] [] [] []

private theorem body_run (d t xs : Bits) (p : Bits × Bits) (b : Bool)
    (hd : 0 < d.length) (hr : p.2.length = d.length) :
    Runs body (frame d t (b::xs) p) (frame d t xs (feed d p b)) (500*(d.length+1)) := by
  have q := protectedPass (stepPass d p.2 b hd hr) t (digits xs) (digits p.1)
  rw [List.cons_append] at q
  let c := Sub.ok (shifted p.2 b) d
  let z := Sub.residue (shifted p.2 b) d
  have s : Runs (grab 0 (fun v => insertBit 2 v))
      (box (c::((digits z ++ digits d) ++ t)) (digits xs) (digits p.1) [] [] [] [] [])
      (frame d t xs (feed d p b)) 6 :=
    grab0 (n:=3) ((atop2 c).seq (atop2 true))
  have r := grab1 (v:=b) (k:=fun a => lift (lift (step a)) ~~ grab 0 (fun v => insertBit 2 v))
    (q.seq s)
  exact ((discard1 true).seq r).le (by omega)

private theorem loop_run (d t xs : Bits) (p : Bits × Bits)
    (hd : 0 < d.length) (hr : p.2.length = d.length) :
    Runs (.loop 1 body) (frame d t xs p) (frame d t [] (xs.foldl (feed d) p))
      (xs.length*(500*(d.length+1)+1)+1) := by
  induction xs generalizing p with
  | nil =>
    rw [List.length_nil,zero_mul,zero_add]
    exact Runs.stop rfl
  | cons b xs ih =>
    have len : (feed d p b).2.length = d.length := by
      change (Sub.residue (shifted p.2 b) d).length = _
      rw [Sub.residue_length,shift_length _ _ (by omega),hr]
    have r := Runs.more (i:=1) rfl (body_run d t xs p b hd hr) (ih _ len)
    exact r.le (by rw [List.length_cons,Nat.succ_mul xs.length]; omega)

/-- Generate the initial zero remainder at the divisor's width. -/
def blank : Op := clone ~~ clone ~~ Add.scan Sub.rule false true

theorem blankPass (d : Bits) :
    Pass blank (digits d) (digits (Sub.diff d d) ++ digits d) (260*(d.length+1)) := by
  have q := (clone_ok d).keep (digits d)
  have r := (Add.scanPass Sub.rule false true d d rfl).keep (digits d)
  exact ((clone_ok d).thenDo (q.thenDo r)).le (by omega)

def start : Op := flipP 0 1 ~~ .push 2 false ~~ lift (lift blank)
def close : Op := .pop 1 ~~ flipP 2 1 ~~ flipP 1 0 ~~ dip (dip dropWord)

private theorem start_run (x d t : Bits) (h : x.length = d.length) :
    Runs start (init ((digits x ++ digits d) ++ t))
      (frame d t x.reverse ([],Sub.diff d d)) (280*(d.length+1)) := by
  rw [initial,List.append_assoc]
  have p := send01 (a:=digits d ++ t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) x
  rw [List.append_nil] at p
  have q := protectedPass (blankPass d) t (digits x.reverse) (digits [])
  exact (p.seq ((atop2 false).seq q)).le (by omega)

private theorem close_run (d t : Bits) (p : Bits × Bits)
    (hq : p.1.length = d.length) (hr : p.2.length = d.length) :
    Runs close (frame d t [] p) (init ((digits p.1 ++ digits p.2) ++ t))
      (80*(d.length+1)) := by
  have q := send21 (a:=(digits p.2 ++ digits d) ++ t) (b:=[]) (c:=[]) (d:=[])
    (e:=[]) (f:=[]) (g:=[]) (h:=[]) p.1
  rw [List.append_nil,List.append_nil] at q
  have r := send10 (a:=(digits p.2 ++ digits d) ++ t) (b:=[]) (c:=[]) (d:=[])
    (e:=[]) (f:=[]) (g:=[]) (h:=[]) p.1.reverse
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at r
  have s := (((drop_ok d).dipWord p.2).dipWord p.1) t
  rw [List.append_nil,List.append_assoc (digits p.1) (digits p.2 ++ digits d),initial] at s
  exact ((discard1 false).seq (q.seq (r.seq s))).le (by omega)

/-- The loop scans the numerator from its most significant end. Each quotient
bit is pushed immediately, so the final quotient is little endian. -/
def program : Op := start ~~ .loop 1 body ~~ close

theorem pass (x d : Bits) (h : x.length = d.length) (hd : 0 < val d) :
    Pass program (digits x ++ digits d)
      (digits (divide x d).1 ++ digits (divide x d).2) (1000*(d.length+1)^2) := by
  intro t
  have pos : 0 < d.length := by
    cases d with
    | nil => exact False.elim (Nat.lt_irrefl 0 hd)
    | cons b d => exact Nat.succ_pos _
  have u := start_run x d t h
  have v := loop_run d t x.reverse ([],Sub.diff d d) pos (Sub.diff_length d d)
  have z := spec x d h hd
  have r := close_run d t (divide x d) z.1 z.2.1
  apply (u.seq (v.seq r)).le
  rw [List.length_reverse,h]
  nlinarith [Nat.zero_le (d.length^2)]

#print axioms shift_value
#print axioms spec
#print axioms stepPass
#print axioms blankPass
#print axioms pass
end FastLaw.TM.Div
