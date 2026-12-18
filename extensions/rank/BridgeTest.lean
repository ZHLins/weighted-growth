import BridgeRank

namespace FastLaw.TM.Bridge
open FastLaw.Hom FastLaw.TM.LocalCut
variable {d a r : ℕ}

/-- Factorizations restricted to the discarded generators can always be padded. -/
theorem factors_on (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (h : ∀ i, i ∉ B → (A i).rank ≤ r) :
    ∃ C : Fin a → Matrix (Fin d) (Fin r) ℚ, ∃ R : Fin a → Matrix (Fin r) (Fin d) ℚ,
      ∀ i, i ∉ B → A i = C i * R i := by
  have H (i : Fin a) : ∃ c : Matrix (Fin d) (Fin r) ℚ,
      ∃ f : Matrix (Fin r) (Fin d) ℚ, i ∉ B → A i = c * f := by
    by_cases hi : i ∈ B
    · exact ⟨0,0,fun h' => False.elim (h' hi)⟩
    obtain ⟨c,f,eq⟩ := factor (A i) (h i hi)
    exact ⟨c,f,fun _ => eq⟩
  choose C R fac using H
  exact ⟨C,R,fac⟩

/-- Inputs here include the rectangular factors. -/
def check (A : Fin a → Mat ℚ d) (C : Fin a → Matrix (Fin d) (Fin r) ℚ)
    (R : Fin a → Matrix (Fin r) (Fin d) ℚ) : Bool :=
  let P := probes A r
  (List.finRange a).all fun i =>
    P.all fun X => P.all fun Y =>
      let p := sliced (R i) (C i) X Y
      decide (((pair r).1.map p).prod = ((pair r).2.map p).prod)

theorem check_correct (A : Fin a → Mat ℚ d) (C : Fin a → Matrix (Fin d) (Fin r) ℚ)
    (R : Fin a → Matrix (Fin r) (Fin d) ℚ) (fac : ∀ i, A i = C i * R i)
    (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔ check A C R = true := by
  rw [growth_test A ∅ C R (fun i _ => fac i) hr hd ha]
  simp [check,Fails,Subsemigroup.closure_empty]
  intro _ _ hx
  exact False.elim hx

/-- Number of two-variable law comparisons, with early termination ignored.
This counts tests and does not assert a bit-time bound for a comparison. -/
theorem comparison_bound (A : Fin a → Mat ℚ d) (h : ∀ i, (A i).rank ≤ r)
    (hr : 0 < r) :
    a * (probes A r).length^2 ≤ a^5 * (2^(6*r^3)+1)^2 := by
  by_cases ha : a = 0
  · simp [ha]
  have hp := (small_rank_probes A h hr).1
  have hs : (probes A r).length ≤ a*a*(2^(6*r^3)+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact hp.trans (Nat.add_le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero ha)
      (Nat.pos_of_ne_zero ha)) _)
  refine (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hs 2)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

#print axioms factors_on
#print axioms check_correct
#print axioms comparison_bound
end FastLaw.TM.Bridge
