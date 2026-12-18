import VPair

namespace FastLaw.TM

open WG.Tape WG.Input WG.Gen
open WG.Bin (val bit)

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem V.binaryZero (a : V b x u) : V b x (fun i => fixed (u i).length 0) :=
  a.zeroBits.congr fun _ => (fixed_zero _).symm

private theorem invertBit (v : Bool) :
    Pass (grab 0 (fun c => pushAll 0 (digits [!c]))) [v] (digits [!v]) 10 :=
  Sub.grabPass (b:=v) (k:=fun c => pushAll 0 (digits [!c])) (literal (digits [!v]))

theorem V.binaryLess (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => [decide (val (u i) < val (v i))]) := by
  refine ⟨a.src,(a.both c).trans (Space.pass (.seq Sub.cmp (grab 0 (fun z => pushAll 0 (digits [!z]))))
    (a.dst.duo c.dst) ((a.dst.linear 90).add (Lin.num b 11)) (fun i => ?_))⟩
  have e : (!decide (val (v i) ≤ val (u i))) = decide (val (u i) < val (v i)) := by
    by_cases h : val (u i) < val (v i)
    · simp [h, Nat.not_le_of_gt h]
    · simp [h, Nat.le_of_not_lt h]
  have p := (Sub.cmpPass _ _ (len i)).thenDo (invertBit _)
  rw [e] at p
  exact p

theorem V.binaryEq (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => [decide (val (u i) = val (v i))]) := by
  have z := V.const a.src [false]
  have t := V.const a.src [true]
  have l := a.binaryLess c len
  have r := c.binaryLess a (fun i => (len i).symm)
  refine (l.branch z (r.branch z t)).congr fun i => ?_
  rcases lt_trichotomy (val (u i)) (val (v i)) with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h,h.ne']

theorem V.binaryIsZero (a : V b x u) :
    V b x (fun i => [decide (val (u i) = 0)]) := by
  refine (a.binaryEq a.binaryZero (fun i => (fixed_length _ _).symm)).congr fun i => ?_
  rw [fixed_exact (by positivity : 0 < 2^(u i).length)]

/-- Saturating natural subtraction, including the zero-width case. -/
theorem V.binarySub (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => fixed (u i).length (val (u i) - val (v i))) := by
  have p : V b x (fun i => Sub.diff (u i) (v i)) :=
    a.bitScan c len Sub.rule false true
  refine ((a.binaryLess c len).branch a.binaryZero p).congr fun i => ?_
  by_cases h : val (u i) < val (v i)
  · simp [h,Nat.sub_eq_zero_of_le h.le]
  · simp only [decide_eq_true_eq,ite_eq_right h]
    exact fixed_unique _ (Sub.diff_length _ _) (Sub.diff_value _ _ (len i) (Nat.le_of_not_lt h))

theorem V.binaryAdd (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => fixed (u i).length (val (u i) + val (v i))) := by
  refine (a.modAdd c len).congr fun i => ?_
  have h := Add.value_mod false (u i) (v i) (len i)
  rw [show bit false = 0 from rfl,add_zero] at h
  exact (fixed_unique _ (Add.length false false (u i) (v i)) h).trans (fixed_mod _ _)


#print axioms V.binaryZero
#print axioms V.binaryAdd
#print axioms V.binaryLess
#print axioms V.binaryEq
#print axioms V.binaryIsZero
#print axioms V.binarySub
end FastLaw.TM
