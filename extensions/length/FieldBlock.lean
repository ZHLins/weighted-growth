import RunPolynomial

/- The first and second coordinates are finite extensions of the
   rationals inside the complex field. All maps act over the rationals. -/
namespace LawBound
open IntermediateField
noncomputable section
variable {U V : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]

def multBy (a : U) (ha : a ≠ 0) : U ≃ₗ[ℚ] U where
  toFun x := a * x
  invFun x := a⁻¹ * x
  left_inv := inv_mul_cancel_left₀ ha
  right_inv := mul_inv_cancel_left₀ ha
  map_add' x y := mul_add a x y
  map_smul' s x := by simp [Algebra.smul_def,mul_left_comm]

theorem multBy_finite (a : U) (ha : a ≠ 0) (h : IsOfFinOrder a) :
    IsOfFinOrder (multBy a ha) := by
  have pow (n : ℕ) (x : U) : (multBy a ha ^ n) x = a^n * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_assoc]
      rfl
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨orderOf a,h.orderOf_pos,?_⟩
  apply LinearEquiv.ext
  intro x
  rw [pow,pow_orderOf_eq_one,one_mul]
  rfl

theorem lift_torsion (a : U) (h : IsOfFinOrder (a : ℂ)) : IsOfFinOrder a := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf (a:ℂ),h.orderOf_pos,?_⟩
  exact Subtype.ext (by rw [IntermediateField.coe_pow,pow_orderOf_eq_one];rfl)

/-- The block W for coordinate i. -/
def bridge (U : IntermediateField ℚ ℂ) (e : Module.Basis ι ℚ V) (i : ι) : V →ₗ[ℚ] U :=
  (e.coord i).smulRight (1 : U)

theorem reconstruct (U : IntermediateField ℚ ℂ) (e : Module.Basis ι ℚ V) (x : V) :
    ∑ i, (bridge U e i x : ℂ) * (e i : ℂ) = (x : ℂ) := by
  calc
    _ = ∑ i, (((e.repr x i) • e i : V) : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [bridge, LinearMap.smulRight_apply, Module.Basis.coord_apply,
        IntermediateField.coe_smul,IntermediateField.coe_smul]
      simp only [IntermediateField.coe_one, Algebra.smul_def, mul_one]
    _ = _ := by
      change ∑ i, V.val ((e.repr x i) • e i) = V.val x
      rw [← map_sum, e.sum_repr]

theorem rational_degree {a : ℂ} (ha : IsOfFinOrder a) :
    Module.finrank ℚ ℚ⟮a⟯ = (minpoly ℚ a).natDegree :=
  IntermediateField.adjoin.finrank (WG.Spectrum.integralRoot a ha)

#print axioms multBy_finite
#print axioms lift_torsion
#print axioms reconstruct
#print axioms rational_degree
end
end LawBound
