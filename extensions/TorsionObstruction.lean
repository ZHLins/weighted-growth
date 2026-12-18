import FieldBoundary
import Mathlib.GroupTheory.FiniteAbelian.Basic

/- In arbitrary characteristic, infinitely many roots of unity obstruct
   passage from finitely generated subgroups to an entire linear group.
   The obstruction occurs already for triangular two by two matrices. -/
namespace Constants
open Matrix FieldBoundary
open scoped commutatorElement
noncomputable section
variable {K : Type} [Field K]

theorem dil_shift (a : Kˣ) (b : K) : dil a * shift b = shift ((a : K) * b) * dil a := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shift, dil, Matrix.mul_apply, Fin.sum_univ_two]

/-- All translations and precisely the torsion dilations. -/
def affineTorsion (K : Type) [Field K] : Subgroup (GL (Fin 2) K) where
  carrier := {g | ∃ (b : K) (a : Kˣ), IsOfFinOrder a ∧ g = shift b * dil a}
  one_mem' := ⟨0, 1, IsOfFinOrder.one, by rw [shift_zero, dil_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨b, a, ha, rfl⟩ ⟨d, c, hc, rfl⟩
    refine ⟨b + (a : K) * d, a*c, ha.mul hc, ?_⟩
    rw [shift_add, dil_mul, mul_assoc, ← mul_assoc (dil a), dil_shift]
    simp only [mul_assoc]
  inv_mem' := by
    rintro _ ⟨b, a, ha, rfl⟩
    have ht : (shift b)⁻¹ = shift (-b) := by
      rw [inv_eq_iff_mul_eq_one, ← shift_add, add_neg_cancel, shift_zero]
    have hd : (dil a)⁻¹ = dil (a⁻¹) := by
      rw [inv_eq_iff_mul_eq_one, ← dil_mul, mul_inv_cancel, dil_one]
    exact ⟨((a⁻¹ : Kˣ) : K) * (-b), a⁻¹, ha.inv,
      by rw [_root_.mul_inv_rev, ht, hd, dil_shift]⟩

theorem det_affine (b : K) (a : Kˣ) : GeneralLinearGroup.det (shift b * dil a) = a := by
  apply Units.ext
  rw [map_mul, Units.val_mul, GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.val_det_apply]
  simp [shift, dil, Matrix.det_fin_two]

/-- The determinant on any finitely generated subgroup has finite image.
    Its kernel consists of translations, so is abelian. -/
theorem locally_abelian (l : List (affineTorsion K)) :
    ∃ A : Subgroup (WG.Hull.words l), IsMulCommutative A ∧ A.FiniteIndex := by
  let D := WG.Hull.words l
  let e := (affineTorsion K).subtype.comp D.subtype
  let f := GeneralLinearGroup.det.comp e
  have fg : Group.FG D := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨_, rfl, l.finite_toSet⟩)
  have : Group.FG f.range := Group.fg_of_surjective f.rangeRestrict_surjective
  have tor : IsMulTorsion f.range := by
    rintro ⟨u, x, rfl⟩
    obtain ⟨b, a, ha, eq⟩ := x.val.property
    have val : f x = a := by
      change GeneralLinearGroup.det x.val.val = a
      rw [eq, det_affine]
    obtain ⟨n, hn, he⟩ := ha.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext ?_⟩
    change f x ^ n = 1
    rw [val, he]
  have : Finite f.range := CommGroup.finite_of_fg_isMulTorsion _ tor
  refine ⟨f.ker, isMulCommutative_iff.mpr ?_, Subgroup.finiteIndex_ker f⟩
  have trans (x : f.ker) : ∃ b : K, e x.val = shift b := by
    obtain ⟨b, a, _, eq⟩ := x.val.val.property
    have he : GeneralLinearGroup.det x.val.val.val = 1 := x.property
    rw [eq, det_affine] at he
    refine ⟨b, ?_⟩
    change x.val.val.val = _
    rw [eq, he, dil_one, mul_one]
  intro x y
  obtain ⟨b, hb⟩ := trans x
  obtain ⟨d, hd⟩ := trans y
  apply f.ker.subtype_injective
  apply D.subtype_injective
  apply (affineTorsion K).subtype_injective
  change e (x.val * y.val) = e (y.val * x.val)
  rw [map_mul, map_mul, hb, hd, ← shift_add, ← shift_add, add_comm]

theorem meet_affine {I : Type} [Infinite I] (P : Subgroup (affineTorsion K)) [P.FiniteIndex]
    (f : I → affineTorsion K) : ∃ i j, i ≠ j ∧ (f i)⁻¹ * f j ∈ P := by
  by_contra! hn
  refine not_injective_infinite_finite (fun i => (f i : affineTorsion K ⧸ P)) ?_
  intro i j h
  by_contra hne
  exact hn i j hne (QuotientGroup.eq.mp h)

/-- Each finite-index subgroup contains both a nonidentity translation
    and a nonidentity dilation. Their repeated commutators never vanish. -/
theorem affine_nonvirtual (h : Set.Infinite {x : K | IsOfFinOrder x}) :
    ¬ Group.IsVirtuallyNilpotent (affineTorsion K) := by
  let S := {x : K | IsOfFinOrder x}
  let : Infinite S := h.to_subtype
  let u (x : S) := Units.mk0 x.val x.property.isUnit.ne_zero
  have tors (x : S) : IsOfFinOrder (u x) := by
    obtain ⟨n, hn, he⟩ := x.property.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext he⟩
  let t (x : S) : affineTorsion K :=
    ⟨shift x.val, x.val, 1, IsOfFinOrder.one, by rw [dil_one, mul_one]⟩
  let d (x : S) : affineTorsion K :=
    ⟨dil (u x), 0, u x, tors x, by rw [shift_zero, one_mul]⟩
  rintro ⟨P, hn, hf⟩
  obtain ⟨x, y, hxy, ht⟩ := meet_affine P t
  obtain ⟨v, w, hvw, hd⟩ := meet_affine P d
  have ht' : ((t x)⁻¹ * t y).val = shift (-x.val + y.val) := by
    change (shift x.val)⁻¹ * shift y.val = _
    have inv : (shift x.val)⁻¹ = shift (-x.val) := by
      rw [inv_eq_iff_mul_eq_one, ← shift_add, add_neg_cancel, shift_zero]
    rw [inv, shift_add]
  have hd' : ((d v)⁻¹ * d w).val = dil ((u v)⁻¹ * u w) := by
    change (dil (u v))⁻¹ * dil (u w) = _
    have inv : (dil (u v))⁻¹ = dil ((u v)⁻¹) := by
      rw [inv_eq_iff_mul_eq_one, ← dil_mul, mul_inv_cancel, dil_one]
    rw [inv, dil_mul]
  have nz : (1 : K) - (((u v)⁻¹ * u w : Kˣ) : K) ≠ 0 := by
    intro he
    have he' : (u v)⁻¹ * u w = 1 := Units.ext (sub_eq_zero.mp he).symm
    exact hvw (Subtype.ext (congrArg Units.val (inv_mul_eq_one.mp he')))
  have lower (n : ℕ) : ∃ (g : affineTorsion K) (z : K),
      g ∈ P.lowerCentralSeries n ∧ z ≠ 0 ∧ g.val = shift z := by
    induction n with
    | zero =>
      refine ⟨_, _, ht, ?_, ht'⟩
      exact fun he => hxy (Subtype.ext (neg_add_eq_zero.mp he))
    | succ n ih =>
      obtain ⟨g, z, hg, hz, eg⟩ := ih
      refine ⟨⁅g, (d v)⁻¹ * d w⁆, _, ?_, mul_ne_zero nz hz, ?_⟩
      · rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hg hd
      · change (affineTorsion K).subtype ⁅g, (d v)⁻¹ * d w⁆ = _
        rw [map_commutatorElement]
        change ⁅g.val, ((d v)⁻¹ * d w).val⁆ = _
        rw [eg, hd', FieldBoundary.comm]
  obtain ⟨n, hbot⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries P).mp hn
  obtain ⟨g, z, hg, hz, eg⟩ := lower n
  rw [hbot, Subgroup.mem_bot] at hg
  exact shift_ne z hz (eg.symm.trans (congrArg Subtype.val hg))

theorem torsion_obstruction (h : Set.Infinite {x : K | IsOfFinOrder x}) :
    ∃ H : Subgroup (GL (Fin 2) K), (∀ l : List H, Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent H := by
  refine ⟨affineTorsion K, fun l => ?_, affine_nonvirtual h⟩
  obtain ⟨A, ha, hi⟩ := locally_abelian l
  exact ⟨A, inferInstance, hi⟩

#check locally_abelian
#check torsion_obstruction
#print axioms locally_abelian
#print axioms affine_nonvirtual
#print axioms torsion_obstruction
end
end Constants
