import QuarticRoute
import VValidate

namespace FastLaw.TM
open WG.Tape WG.Input WG.Multi

/-- Uniform compilation from canonical violation checks to two physical
machines on all raw inputs. Both use at most C (s+1)^4 cells. -/
theorem quartic_of_canonical
    (h : ∃ (p : Op) (L : Case → ℕ), Lin Case.budget L ∧ ∀ i : Case,
      BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)])) :
    ∃ (q : Op) (hw : 1 < width q) (C : ℕ), 0 < C ∧ FiniteGuard q ∧
      ∀ z : Bits, ∃ b : Bool, Motion.Facts q hw z b (C*fourth z) ∧
        ST.Facts q hw z b (C*fourth z) ∧ Accounted q hw z ∧ (b = true ↔ Accepts z) := by
  obtain ⟨_,_,bound,run⟩ := h
  exact quartic_of_all (Dispatch.quartic_runs validate_fourth bound run)

#print axioms quartic_of_canonical
end FastLaw.TM
