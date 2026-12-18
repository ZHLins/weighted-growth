import BridgeTest

namespace FastLaw.TM.Bridge
open FastLaw.Hom FastLaw.TM.LocalCut
variable {d a r m n : ℕ} {A : Fin a → Mat ℚ d}

theorem run_mono (A : Fin a → Mat ℚ d) (m : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (k : ℕ) (B Q : List (Mat ℚ d)) : B.length ≤ (Hom.run A m test k B Q).length := by
  induction k generalizing B Q with
  | zero => exact le_rfl
  | succ k ih =>
    cases Q with
    | nil => exact le_rfl
    | cons X Q =>
      rw [run_cons]
      split
      · exact ih _ _
      · exact (Nat.le_succ B.length).trans (ih (X::B) _)

/-- If the final output has b entries, no more than a*b children are
ever enqueued. The comparison does not require correctness of the test. -/
theorem run_agree (A : Fin a → Mat ℚ d) (m : ℕ) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (k q : ℕ) (B Q : List (Mat ℚ d)) (le : k ≤ q)
    (budget : Q.length + (Hom.run A m test q B Q).length*a ≤ k + B.length*a) :
    Hom.run A m test k B Q = Hom.run A m test q B Q := by
  induction k generalizing q B Q with
  | zero =>
    have h := Nat.mul_le_mul_right a (run_mono A m test q B Q)
    have eq : Q.length = 0 := by omega
    have := List.length_eq_zero_iff.mp eq
    subst Q
    cases q <;> rfl
  | succ k ih =>
    cases q with
    | zero => omega
    | succ q =>
      cases Q with
      | nil => rfl
      | cons X Q =>
        rw [run_cons,run_cons]
        rw [List.length_cons,run_cons] at budget
        split
        next h =>
          rw [ite_eq_left h] at budget
          exact ih _ _ _ (by omega) (by omega)
        next h =>
          rw [ite_eq_right h] at budget
          apply ih _ _ _ (by omega)
          have len : (children A X).length = a := by rw [children,List.length_ofFn]
          rw [List.length_append,len,List.length_cons,Nat.succ_mul]
          omega

theorem Cap.reduced_eq (cap : Cap A m n) : reduced A m n = select A m (reject m) := by
  by_cases le : n ≤ bound d m
  · apply run_agree _ _ _ _ _ _ _ (Nat.mul_le_mul_right a (Nat.succ_le_succ le))
    have h := (Cap.start cap (Nat.mul_le_mul_right a (Nat.succ_le_succ le)) _ (reject_iff m)).1
    rw [List.length_ofFn,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.add_comm a]
    conv_rhs => rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  · have le' := le_of_not_ge le
    have std : Cap A m (bound d m) := fun B _ => poolSize m B
    symm
    apply run_agree _ _ _ _ _ _ _ (Nat.mul_le_mul_right a (Nat.succ_le_succ le'))
    have h := (Cap.start std (Nat.mul_le_mul_right a (Nat.succ_le_succ le')) _ (reject_iff m)).1
    rw [List.length_ofFn,List.length_nil,Nat.zero_mul,Nat.add_zero,Nat.add_comm a]
    conv_rhs => rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

def quick (A : Fin a → Mat ℚ d) (C : Fin a → Matrix (Fin d) (Fin r) ℚ)
    (R : Fin a → Matrix (Fin r) (Fin d) ℚ) : Bool :=
  let P := 1 :: reduced A (degree r) (a*a*capacity r)
  (List.finRange a).all fun i =>
    P.all fun X => P.all fun Y =>
      let p := sliced (R i) (C i) X Y
      decide (((pair r).1.map p).prod = ((pair r).2.map p).prod)

theorem quick_correct (A : Fin a → Mat ℚ d) (C : Fin a → Matrix (Fin d) (Fin r) ℚ)
    (R : Fin a → Matrix (Fin r) (Fin d) ℚ) (fac : ∀ i, A i = C i * R i)
    (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔ quick A C R = true := by
  have cap : Cap A (degree r) (a*a*capacity r) := by
    simpa only [Cap,Fintype.card_prod,Fintype.card_fin,capacity] using
      (endpoints A C R fac).rank (degree r)
  rw [quick,cap.reduced_eq]
  exact check_correct A C R fac hr hd ha

#print axioms run_mono
#print axioms run_agree
#print axioms Cap.reduced_eq
#print axioms quick_correct
end FastLaw.TM.Bridge
