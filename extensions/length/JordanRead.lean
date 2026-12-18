import JordanMoves

namespace LawBound
open Polynomial

/-- Apply the product to the homogeneous origin. The first coordinates are
the coefficients of the translated run polynomial through degree `n - 1`. -/
theorem jordan_read (n : ℕ) (c : ℚ) (w : List Bool) :
    let z := (w.map (jordan n c)).prod (0,1)
    z.2 = 1 ∧ ∀ j : Fin n, (z.1 j : ℂ) = ((runs w).comp (X + C (c : ℂ))).coeff j.val := by
  induction w with
  | nil => simp [runs_nil]
  | cons b w ih =>
    let z := (w.map (jordan n c)).prod (0,1)
    have ez : z.2 = 1 := ih.1
    have coeff (j : Fin n) :
        (z.1 j : ℂ) = ((runs w).comp (X + C (c : ℂ))).coeff j.val := ih.2 j
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    cases b
    · rw [jordan_false]
      refine ⟨ez, fun j => ?_⟩
      change (↑((if j.val = 0 then z.2 else 0) + z.1 j) : ℂ) = _
      rw [runs_false, add_comp, one_comp, coeff_add, coeff_one, Rat.cast_add, ez, coeff]
      by_cases h : j.val = 0 <;> simp [h]
    · rw [jordan_true]
      refine ⟨ez, fun j => ?_⟩
      change (↑(c * z.1 j + (if j.val = 0 then 0 else z.1 ⟨j.val - 1, by omega⟩)) : ℂ) = _
      rw [runs_true, mul_comp, X_comp, add_mul, coeff_add, coeff_C_mul,
        Rat.cast_add, Rat.cast_mul, coeff, add_comm]
      congr 1
      rcases j with ⟨_ | j,hj⟩
      · simp
      · simpa [coeff_X_mul] using coeff ⟨j,by omega⟩

/-- Equality on the Jordan test forces multiplicity at least `n` at `c`.
The extraction itself works for every rational center. -/
theorem jordan_dvd {n : ℕ} {u v : List Bool} {c : ℚ}
    (e : (u.map (jordan n c)).prod = (v.map (jordan n c)).prod) :
    (X - C (c : ℂ)) ^ n ∣ runs u - runs v := by
  rw [X_sub_C_pow_dvd_iff, sub_comp, X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub, sub_eq_zero]
  have h := (jordan_read n c u).2 ⟨j,hj⟩
  rw [e] at h
  exact h.symm.trans ((jordan_read n c v).2 ⟨j,hj⟩)

#check jordan_dvd
#print axioms jordan_read
#print axioms jordan_dvd

end LawBound
