import InputFields
import GcdTape

namespace FastLaw.TM

open WG.Tape WG.Gen
open WG.Bin (val)
variable {ι : Type} {b : ι → ℕ} {x u v t : ι → Bits} {p q : ι → Bool}

private theorem andFlag (a : F b x (fun i => [p i])) (c : F b x (fun i => [q i])) :
    F b x (fun i => [p i && q i]) :=
  (a.branch c (F.const a.src [false])).congr fun i => by cases p i <;> rfl

private theorem orFlag (a : F b x (fun i => [p i])) (c : F b x (fun i => [q i])) :
    F b x (fun i => [p i || q i]) :=
  (a.branch (F.const a.src [true]) c).congr fun i => by cases p i <;> rfl

private theorem notFlag (a : F b x (fun i => [p i])) :
    F b x (fun i => [!(p i)]) :=
  (a.branch (F.const a.src [false]) (F.const a.src [true])).congr fun i => by
    cases p i <;> rfl

private theorem threshold (n : ℕ) :
    val (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,WG.Bin.val_low,ih,pow_succ']

/-- All fields are allowed, including the empty word and arbitrarily many
redundant high zeros. One extra bit also covers the empty-word threshold. -/
theorem F.trimCheck (a : F b x u) : F b x (fun i => [WG.Valid.trim (u i)]) := by
  have one := F.const a.src (un 1)
  have width := a.length.add (n:=fun _ => 1) one
  have k := a.length.minus (n:=fun _ => 1) one
  have low : F b x (fun i => List.replicate ((u i).length-1) false) :=
    k.zeroBits.congr fun i => by simp [un]
  have cmp := (a.toFixed width).binaryLess
    ((low.append (F.const a.src [true])).toFixed width) (fun _ => by simp)
  have correct : F b x (fun i => [decide (val (u i) < 2^((u i).length-1))]) := by
    refine cmp.congr fun i => ?_
    have left : val (u i) < 2^((u i).length+1) :=
      (WG.Bin.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have right : (2:ℕ)^((u i).length-1) < 2^((u i).length+1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    rw [threshold,fixed_exact left,fixed_exact right]
  exact orFlag a.isEmpty (notFlag correct)

private theorem room (u v t : Bits) :
    let w := u.length + v.length + t.length + 1
    val u < 2^w ∧ val v < 2^w ∧ val t < 2^w ∧ val u + val v < 2^w ∧ 1 < 2^w := by
  intro w
  let n := u.length + v.length + t.length
  have l : val u < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have r : val v < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  have d : val t < 2^n := (WG.Bin.val_lt _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold n; omega))
  rw [show w = n+1 from rfl,pow_succ]
  omega

private theorem arithmeticFlags (a : F b x u) (c : F b x v) (e : F b x t) :
    F b x (fun i => [decide (0 < val (t i))]) ∧
    F b x (fun i => [decide (Nat.gcd (val (u i) + val (v i)) (val (t i)) = 1)]) := by
  let w := fun i => (u i).length + (v i).length + (t i).length + 1
  have width : F b x (fun i => un (w i)) :=
    ((a.length.add c.length).add e.length).add (n:=fun _ => 1) (F.const a.src (un 1))
  have fit := fun i => room (u i) (v i) (t i)
  have den := e.toFixed width
  have num : F b x (fun i => fixed (w i) (val (u i) + val (v i))) := by
    refine ((a.toFixed width).binaryAdd (c.toFixed width) (fun _ => by simp)).congr fun i => ?_
    rw [fixed_length,fixed_exact (fit i).1,fixed_exact (fit i).2.1]
  have g := num.binaryGcd den (fun _ => by simp)
  have one : F b x (fun i => fixed (w i) 1) := (width.zconst 1).zabs
  constructor
  · refine (notFlag den.binaryIsZero).congr fun i => ?_
    rw [fixed_exact (fit i).2.2.1]
    cases val (t i) <;> simp
  · refine (g.binaryEq one (fun _ => by simp)).congr fun i => ?_
    rw [gcd_exact _ _ (by simp),fixed_exact (fit i).2.2.2.1,
      fixed_exact (fit i).2.2.1,fixed_exact (fit i).2.2.2.2]

/-- Total check on three arbitrary bit lists. The two numerator channels
may both be empty (zero), but may not both be nonempty. The magnitude sum
is evaluated at a width sufficient even when both channels are occupied. -/
theorem F.goodCheck (a : F b x u) (c : F b x v) (e : F b x t) :
    F b x (fun i => [WG.Valid.good (u i) (v i) (t i)]) := by
  have fields := andFlag (andFlag a.trimCheck c.trimCheck) e.trimCheck
  have sign := orFlag a.isEmpty c.isEmpty
  obtain ⟨pos,reduced⟩ := arithmeticFlags a c e
  exact andFlag (andFlag (andFlag fields sign) pos) reduced

#print axioms F.trimCheck
#print axioms F.goodCheck
end FastLaw.TM
