import LocalCriterion
import RestrictScalars
import TorsionObstruction

namespace Constants
open Matrix WG.Hull WG.Spectrum
variable {K F : Type} [Field K] [Field F]

/-- Dimension two alone forces finiteness of the roots of unity. -/
theorem roots_of_local_two (h : Local K 2) : Set.Finite {x : K | IsOfFinOrder x} := by
  by_contra infinite
  obtain ⟨H,hH,no⟩ := torsion_obstruction infinite
  exact no (h H hH)

/-- A necessary condition in arbitrary characteristic. No common bound
    over all finite extensions of a given degree is asserted. -/
theorem extension_roots (h : ∀ d, 0 < d → Local K d)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    Set.Finite {x : L | IsOfFinOrder x} := by
  by_contra infinite
  obtain ⟨H,hH,no⟩ := torsion_obstruction infinite
  obtain ⟨J,hJ,bad⟩ := descend_failure K L H ⟨hH,no⟩
  exact bad (h _ (Nat.mul_pos (by decide) Module.finrank_pos) J hJ)

theorem extension_roots_positive (h : ∀ d, 0 < d → Positive K d)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] :
    Set.Finite {x : L | IsOfFinOrder x} :=
  extension_roots (K := K) (fun d hd => (fixed_dimension K hd).mpr (h d hd)) L

/-- For a field containing a finite field, dimension two detects the
    local-to-global assertion in every dimension. -/
theorem exact_field [Finite F] [Algebra F K] :
    (Set.Finite {x : K | IsAlgebraic F x} ↔ Local K 2) ∧
    (Local K 2 ↔ ∀ d, 0 < d → Local K d) ∧
    (Local K 2 ↔ Positive K 2) ∧
    (Positive K 2 ↔ ∀ d, 0 < d → Positive K d) := by
  have lo : Set.Finite {x : K | IsAlgebraic F x} ↔ Local K 2 :=
    ⟨fun c => local_of_bounds (finite_constants c) _,
     fun h => constants_of_torsion (roots_of_local_two h)⟩
  have all : Local K 2 → ∀ d, 0 < d → Local K d :=
    fun h d _ => local_of_bounds (finite_constants (lo.mpr h)) d
  have eq := fixed_dimension K (d := 2) (by decide)
  exact ⟨lo,⟨all,fun h => h 2 (by decide)⟩,eq,
    ⟨fun h d hd => (fixed_dimension K hd).mp (all (eq.mpr h) d hd),
     fun h => h 2 (by decide)⟩⟩

/-- A witness against both criteria, with local *finiteness*. -/
theorem both_fail [Finite F] [Algebra F K] (h : Set.Infinite {x : K | IsAlgebraic F x}) :
    ∃ H : Subgroup (GL (Fin 2) K), (∀ l : List H, Finite (words l)) ∧
      (¬ WG.Journal.FreeInside H.toSubsemigroup) ∧ ¬ Group.IsVirtuallyNilpotent H := by
  obtain ⟨H,loc,no⟩ := infinite_constants h
  refine ⟨H,loc,no_pair_of_local H (fun l => ?_),no⟩
  have := loc l
  exact ⟨⊥,(Subgroup.isNilpotent_iff_lowerCentralSeries _).mpr ⟨0,rfl⟩,
    Subgroup.finiteIndex_of_finite⟩

/-- Positive characteristic without choosing an auxiliary finite field. -/
theorem positive_characteristic (K : Type) [Field K] (p : ℕ) [CharP K p] [Fact p.Prime] :
    (Set.Finite {x : K | IsOfFinOrder x} ↔ Local K 2) ∧
    (Set.Finite {x : K | IsOfFinOrder x} ↔ ∀ d, 0 < d → Positive K d) := by
  constructor
  · exact ⟨fun h => local_of_bounds ((torsion_iff K p).mp h) 2,roots_of_local_two⟩
  · exact ⟨fun h _ hd => positive_of_bounds ((torsion_iff K p).mp h) hd,
      fun h => roots_of_local_two ((fixed_dimension K (by decide)).mpr (h 2 (by decide)))⟩

theorem characteristic_zero [CharZero K] [FiniteDimensional ℚ (algebraicClosure ℚ K)] :
    ∀ d, 0 < d → Local K d ∧ Positive K d :=
  fun d hd => ⟨local_of_bounds char_zero d,positive_of_bounds char_zero hd⟩

#check exact_field
#check both_fail
#check extension_roots
#check positive_characteristic
#check characteristic_zero
#print axioms exact_field
#print axioms both_fail
#print axioms extension_roots
#print axioms extension_roots_positive
#print axioms positive_characteristic
#print axioms characteristic_zero
end Constants
