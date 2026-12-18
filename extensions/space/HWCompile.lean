import HWBasic

namespace FastLaw.TM.Motion
open WG.Tape WG.Multi

variable {P : ℕ → Instr} {a e N k L : ℕ}

/-- Concatenating two pieces does not enlarge the head interval. -/
theorem compile_route {p : Op} {s t : Store} (r : BRun L p s t)
    (h : Covers P p a e) (u : a + size p ≤ N) (v : width p ≤ k) :
    Route L (table N k P) (snap N k a s) (snap N k e t) s t := by
  induction r generalizing a e with
  | skip b => exact Route.go b (by omega) (h a le_rfl (by simp [size]))
  | push c d =>
    simp only [size] at u
    have j := h a le_rfl (by simp [size])
    have g := h (a+1) (by omega) (by simp [size])
    simp only [emit,ite_true,Nat.add_one_ne_self,ite_false] at j g
    exact Route.push c d (by omega) j g
  | pop b => exact Route.pop b (by omega) (h a le_rfl (by simp [size]))
  | @seq x y s t z _ _ ih jh =>
    simp only [width] at v
    simp only [size] at u
    have c : Covers P x a (a+size x) := by
      intro j l r
      rw [h j l (by rw [size]; omega),emit]
      exact ite_eq_left r
    have g : Covers P y (a + size x) e := by
      intro j l r
      rw [h j (by omega) (by rw [size]; omega),emit]
      exact ite_eq_right (Nat.not_lt_of_ge l)
    exact (ih c (by omega) (by omega)).trans (jh g (by omega) (by omega))
  | @yes i x y s t b r ih =>
    simp only [width] at v
    simp only [size] at u
    have c : Covers P x (a+1) e := by
      intro j l r'
      rw [h j (by omega) (by rw [size]; omega),emit]
      simp only [ite_eq_right (show j ≠ a by omega),ite_eq_left r']
    have f := h a le_rfl (by rw [size]; omega)
    simp only [emit,ite_true] at f
    have q := Route.test r.src (N := N) (k := k) (by omega) (by omega) f
    simp only [b,ite_true] at q
    exact q.trans (ih c (by omega) (by omega))
  | @no i x y s t b r ih =>
    simp only [width] at v
    simp only [size] at u
    have c : Covers P y (a+1+size x) e := by
      intro j l r'
      rw [h j (by omega) (by rw [size]; omega),emit]
      simp only [ite_eq_right (show j ≠ a by omega),ite_eq_right (Nat.not_lt_of_ge l)]
    have f := h a le_rfl (by rw [size]; omega)
    simp only [emit,ite_true] at f
    have q := Route.test r.src (N := N) (k := k) (by omega) (by omega) f
    simp only [b,Bool.false_eq_true,ite_false] at q
    exact q.trans (ih c (by omega) (by omega))
  | stop b r =>
    simp only [width] at v
    have f := h a le_rfl (by rw [size]; omega)
    simp only [emit,ite_true] at f
    have q := Route.test r (N := N) (k := k) (by omega) (by omega) f
    simp only [b,Bool.false_eq_true,ite_false] at q
    exact q
  | @more i x s t z b r _ ih jh =>
    have f := h a le_rfl (by rw [size]; omega)
    simp only [emit,ite_true] at f
    have z' := jh h u v
    simp only [width] at v
    simp only [size] at u
    have c : Covers P x (a+1) a := by
      intro j l r'
      rw [h j (by omega) (by rw [size]; omega),emit]
      simp only [ite_eq_right (show j ≠ a by omega)]
    have q := Route.test r.src (N := N) (k := k) (by omega) (by omega) f
    simp only [b,ite_true] at q
    exact q.trans ((ih c (by omega) (by omega)).trans z')

theorem compiled_machine {p : Op} {s t : Store} (h : BRun L p s t) :
    Route L (machine p) (boot p s) (stopped p t) s t := by
  apply compile_route h _ (by omega) le_rfl
  intro j _ r
  exact ite_eq_left (show j < size p by omega)

#print axioms compile_route
#print axioms compiled_machine
end FastLaw.TM.Motion
