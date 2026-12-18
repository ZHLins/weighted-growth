import WeightedGrowth
import Mathlib.FieldTheory.AlgebraicClosure

/- The coefficient field need not itself be finitely generated.
   The field denoted by algebraicClosure F K here is the relative algebraic
   closure of F *inside* K. -/
namespace Constants

open WG.Spectrum IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- A bound for the relative algebraic closure passes to the ambient field,
    without any restriction on transcendence degree. -/
theorem of_constants (h : Bounds (algebraicClosure F K)) : Bounds K := by
  apply relativeExtension _ h
  intro x hx
  exact ⟨⟨x, isIntegral_trans x hx⟩, rfl⟩

/-- It suffices that F has a spectral bound and its relative algebraic
    closure in K has finite degree over F. -/
theorem finite_degree [FiniteDimensional F (algebraicClosure F K)] (h : Bounds F) :
    Bounds K :=
  of_constants (F := F) (finiteExtension h)

theorem char_zero {K : Type} [Field K] [CharZero K]
    [FiniteDimensional ℚ (algebraicClosure ℚ K)] : Bounds K :=
  finite_degree (F := ℚ) ratBounds

/-- A finite field of algebraic constants gives bounded-order roots of
    unity in every bounded relative degree. -/
theorem finite_constants (h : Set.Finite {x : K | IsAlgebraic F x}) : Bounds K := by
  have fin : ((algebraicClosure F K : IntermediateField F K) : Set K).Finite :=
    h.subset fun _ hx => mem_algebraicClosure_iff.mp hx
  let : Finite (algebraicClosure F K) := fin
  exact of_constants (F := F) (finiteBounds _)

/-- Degree one yields the ordinary torsion condition in the base field. -/
theorem finite_torsion (h : Bounds K) : Set.Finite {x : K | IsOfFinOrder x} := by
  apply (finiteRoots h 1 K).subset
  intro x hx
  refine ⟨hx, ?_⟩
  rw [minpoly.eq_X_sub_C', Polynomial.natDegree_X_sub_C]

section PositiveCharacteristic
variable [Finite F]

/-- Nonzero algebraic constants over a finite base are roots of unity. -/
theorem constant_torsion {x : K} (hx : IsAlgebraic F x) (hne : x ≠ 0) : IsOfFinOrder x := by
  classical
  let L := F⟮x⟯
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : Finite L := Module.finite_of_finite F
  let y : L := ⟨x, mem_adjoin_simple_self F x⟩
  have hy : y ≠ 0 := fun eq => hne (congrArg Subtype.val eq)
  let u := Units.mk0 y hy
  have hu := isOfFinOrder_of_finite u
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u,hu.orderOf_pos,?_⟩
  exact congrArg (fun v : Lˣ => v.val.val) (pow_orderOf_eq_one u)

/-- In positive characteristic, even the degree-one part of a spectral
    bound forces the constant field to be finite. -/
theorem constants_of_torsion (h : Set.Finite {x : K | IsOfFinOrder x}) :
    Set.Finite {x : K | IsAlgebraic F x} := by
  apply (h.insert (0 : K)).subset
  intro x hx
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  · exact Or.inr (constant_torsion (F := F) hx hx0)

theorem finite_constants_iff :
    Set.Finite {x : K | IsAlgebraic F x} ↔ Bounds K :=
  ⟨finite_constants, fun h => constants_of_torsion (finite_torsion h)⟩

end PositiveCharacteristic

/-- In any positive characteristic, a degree-one torsion check suffices. -/
theorem torsion_iff (K : Type) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    Set.Finite {x : K | IsOfFinOrder x} ↔ Bounds K := by
  let _ := Subfield.fintypeBot K p
  exact ⟨fun h => finite_constants (constants_of_torsion (F := (⊥ : Subfield K)) h),
    finite_torsion⟩

#check finite_degree
#check char_zero
#check finite_constants_iff
#check torsion_iff
#print axioms finite_degree
#print axioms char_zero
#print axioms finite_constants
#print axioms finite_constants_iff
#print axioms torsion_iff

end Constants
