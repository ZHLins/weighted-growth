import FiniteSpace
import EverySpace

namespace InfiniteGrowth
open WG.Public WG.Journal
variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

/-- The restricted two-operator condition already characterizes finite dimension. -/
def Restricted : Prop :=
  ∀ A : Fin 2 → Module.End K V,
    (∀ x : V, ∃ N : ℕ, ∀ w : List (Fin 2), N ≤ w.length → (w.map A).prod x = 0) →
    (∀ w : List (Fin 2), w ≠ [] → (w.map A).prod ^ 5 = 0) →
    Weak (fun n => (ball A n).ncard)

theorem restricted (alt : Alternative K V) : Restricted K V := by
  intro A _ nil
  exact (alt 2 (by decide) A).1.mpr (power_law A (by decide : 0 < 5) nil).2

theorem finite_of_restricted (test : Restricted K V) : FiniteDimensional K V := by
  by_contra h
  obtain ⟨A,loc,nil,_,_,_,fast,_⟩ := every_space K V h
  exact fast (test A loc nil)

theorem characterization :
    (FiniteDimensional K V ↔ Alternative K V) ∧ (Alternative K V ↔ Restricted K V) :=
  ⟨⟨fun h => finite_alternative h,fun h => finite_of_restricted K V (restricted K V h)⟩,
   ⟨restricted K V,fun h => finite_alternative (finite_of_restricted K V h)⟩⟩

#print Alternative
#print Restricted
#check characterization
#print axioms restricted
#print axioms finite_of_restricted
#print axioms characterization
end InfiniteGrowth
