import LocalCriterion
import Mathlib.Tactic.Group

namespace Constants
open Matrix WG.Hull WG.Spectrum
open scoped commutatorElement

/-- If every square is central then the group is nilpotent of class at most two. -/
theorem nilpotent_central_squares {G : Type} [Group G]
    (h : ∀ x y : G, y * x^2 = x^2 * y) : Group.IsNilpotent G := by
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨1 + 1, Subgroup.lowerCentralSeries_succ_eq_bot _ ?_⟩
  rw [Subgroup.lowerCentralSeries_succ]
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  have sq (a : G) : a^2 ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr (h a)
  have comm : ⁅x,y⁆ = (x*y)^2 * (x⁻¹)^2 * (y⁻¹)^2 := by
    rw [commutatorElement_def, pow_two (x*y), mul_assoc (x*y) (x*y),
        mul_assoc x y ((x⁻¹)^2), h x⁻¹ y]
    group
  rw [comm]
  exact (Subgroup.center G).mul_mem ((Subgroup.center G).mul_mem (sq _) (sq _)) (sq _)

variable {E V G : Type} [Field E] [AddCommGroup V] [Module E V] [Group G]

/-- A unipotent involution in characteristic zero is the identity.
    On the image of T - 1, the map T - 1 acts by the nonzero scalar -2. -/
theorem unipotent_involution [CharZero E] (T : Module.End E V) (sq : T^2 = 1)
    (u : IsNilpotent (T - 1)) : T = 1 := by
  obtain ⟨k,hk⟩ := u
  apply LinearMap.ext
  intro v
  let w := T v - v
  have tt : T (T v) = v := by
    have h := congrArg (fun f : Module.End E V => f v) sq
    rw [pow_two] at h
    exact h
  have neg : (T - 1) w = (-2 : E) • w := by
    change T (T v - v) - (T v - v) = _
    rw [map_sub, tt, neg_smul, two_smul]
    unfold w
    abel
  have pow (i : ℕ) : ((T - 1)^i) w = (-2 : E)^i • w := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, neg, smul_smul, pow_succ]
  have z := pow k
  rw [hk, LinearMap.zero_apply] at z
  exact sub_eq_zero.mp ((smul_eq_zero.mp z.symm).resolve_left (by simp))

/-- A finite-dimensional linear representation of exponent two has a
    finite-index kernel in characteristic zero. -/
theorem involution_kernel [IsAlgClosed E] [CharZero E] [FiniteDimensional E V]
    (c : G →* Module.End E V) (sq : ∀ x, c x ^ 2 = 1) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ x ∈ H, c x = 1 := by
  have spec (x : G) (a : E) (ha : Module.End.HasEigenvalue (c x) a) : a^2 = 1 := by
    obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
    have h := hv.pow_apply 2
    rw [sq] at h
    have z : (a^2 - 1) • v = 0 := by rw [sub_smul,one_smul,← h]; exact sub_self _
    exact sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_right hv.2)
  let H := WG.Sample.periods fun x => (c x).charpoly
  refine ⟨H, WG.Sample.charIndex c (finiteCharpoly c (by decide : 0 < 2) spec), ?_⟩
  intro x hx
  have eq : (c (x*1)).charpoly = (c 1).charpoly := hx 1
  rw [mul_one,map_one] at eq
  exact unipotent_involution (c x) (sq x) (nilOfCharpoly eq)

/-- Restrict conjugation to the span of the squares. -/
theorem virtual_squares [IsAlgClosed E] [CharZero E] [FiniteDimensional E V]
    (r : G →* Module.End E V) (faith : Function.Injective r)
    (sq : ∀ x y : G, x^2 * y^2 = y^2 * x^2) : Group.IsVirtuallyNilpotent G := by
  let W := Submodule.span E (Set.range fun y : G => r (y^2))
  let t := conjugation r
  have stable : ∀ x : G, ∀ v ∈ W, t x v ∈ W := by
    intro x
    have le : W ≤ W.comap (t x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      change conjugation r x (r (y^2)) ∈ W
      rw [conjugation_apply,← map_mul,← map_mul]
      exact Submodule.subset_span ⟨x*y*x⁻¹, congrArg r (by simp [pow_two, mul_assoc])⟩
    exact fun _ m => le m
  let c : G →* Module.End E W := {
    toFun := fun x => (t x).restrict (stable x)
    map_one' := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change t 1 v.val = v.val
      rw [map_one]; rfl
    map_mul' := by
      intro x y
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change t (x*y) v.val = t x (t y v.val)
      rw [map_mul]; rfl }
  have invol (x : G) : (c x)^2 = 1 := by
    rw [← map_pow]
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change t (x^2) v.val = v.val
    have le : W ≤ LinearMap.ker (t (x^2) - 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply,sub_eq_zero]
      change conjugation r (x^2) (r (y^2)) = r (y^2)
      rw [conjugation_apply,← map_mul,← map_mul,sq,mul_inv_cancel_right]
    exact sub_eq_zero.mp (le v.property)
  obtain ⟨H,fi,fix⟩ := involution_kernel c invol
  refine ⟨H,nilpotent_central_squares ?_,fi⟩
  intro x y
  have mem : r (x.val^2) ∈ W := Submodule.subset_span (Set.mem_range_self x.val)
  let v : W := ⟨_,mem⟩
  have h := congrArg (fun f : Module.End E W => (f v).val) (fix y.val y.property)
  change conjugation r y.val (r (x.val^2)) = r (x.val^2) at h
  rw [conjugation_apply,← map_mul,← map_mul] at h
  exact Subtype.ext (mul_inv_eq_iff_eq_mul.mp (faith h))

/-- A locally virtually nilpotent group with a faithful real representation
    of degree two is virtually nilpotent. -/
theorem real_rep_two (ρ : G →* Matrix (Fin 2) (Fin 2) ℝ) (inj : Function.Injective ρ)
    (loc : ∀ l : List G, Group.IsVirtuallyNilpotent (words l)) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨r,faith,_⟩ := liftRep (E := AlgebraicClosure ℝ) ρ inj
  apply virtual_squares r faith
  intro x y
  let H := words [x,y]
  let a : H := ⟨x, Subgroup.subset_closure (show x ∈ [x,y] by simp)⟩
  let b : H := ⟨y, Subgroup.subset_closure (show y ∈ [x,y] by simp)⟩
  apply inj
  rw [map_mul,map_mul,map_pow,map_pow]
  exact WG.Squares.commuteSquares (ρ.comp H.subtype) (loc [x,y]) a b

theorem real_two : Local ℝ 2 := by
  intro H loc
  exact real_rep_two ((Units.coeHom _).comp H.subtype)
    (Units.val_injective.comp H.subtype_injective) loc

/-- The same conclusion over any field admitting an embedding into the reals. -/
theorem subreal_two {K : Type} [Field K] (f : K →+* ℝ) : Local K 2 := by
  intro H loc
  let g : GL (Fin 2) K →* GL (Fin 2) ℝ := GeneralLinearGroup.map f
  have inj : Function.Injective g := by
    intro x y e
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact f.injective (congrArg (fun M : GL (Fin 2) ℝ => M.val i j) e)
  exact real_rep_two ((Units.coeHom _).comp (g.comp H.subtype))
    (Units.val_injective.comp (inj.comp H.subtype_injective)) loc

#print axioms subreal_two
#print axioms nilpotent_central_squares
#print axioms unipotent_involution
#print axioms involution_kernel
#print axioms virtual_squares
#print axioms real_rep_two
#print axioms real_two
end Constants
