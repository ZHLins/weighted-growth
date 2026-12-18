import CounterWitness

namespace FastLaw.TM.Slim
open WG.Tape WG.Input WG.Multi

/-- Expose the three subprograms in the very device that realizes the
space bound. This permits analysis of its particular search order. -/
theorem realize (m : game.Linear) :
    ∃ c s p : Op, Devices c s p ∧
      ∃ (hw : 1 < width (device c s p)) (C : ℕ), 0 < C ∧ FiniteGuard (device c s p) ∧
        ∀ z : Bits, ∃ b : Bool, Motion.Facts (device c s p) hw z b (C*fourth z) ∧
          ST.Facts (device c s p) hw z b (C*fourth z) ∧
          Accounted (device c s p) hw z ∧ (b = true ↔ Accepts z) := by
  have empty := V.const Case.rawFits []
  have initial := ((V.refl Case.rawFits).pair empty).pair empty
  obtain ⟨s,p,L,size,setup,serve,run⟩ := game.run_counter_shown correct (game.counter_step m)
    Sum.inl (z:=Case.bits) (initial.both empty) (fun i => 64*(count i+1)) (by
      intro j i _ e
      exact (key_length i).trans_eq (by rw [e]; rfl)) stack_size
  obtain ⟨c,C,valid,r⟩ := Dispatch.quartic_runs_shown validate_fourth (L:=L) size run
  exact ⟨c,s,p,⟨valid,setup,serve⟩,quartic_of_all_shown r⟩

#print axioms realize
end FastLaw.TM.Slim
