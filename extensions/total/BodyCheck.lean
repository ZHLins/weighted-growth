import EatBits
import GoodInput

namespace FastLaw.TM
open WG.Tape WG.Gen

variable {ι : Type} {b d n : ι → ℕ} {x u : ι → Bits}

/-- A cursor advancing on arbitrary bit strings never needs more space
for the remaining input than it had on entry. -/
theorem cursor_bound {f : Bits → Bits} (le : ∀ s, (f s).length ≤ s.length)
    (k : ℕ) (u : Bits) : (f^[k] u).length ≤ u.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (le _).trans ih

theorem F.iterateCursor (count : F b x (fun i => un (n i))) (a : F b x u)
    (f : ι → Bits → Bits) (le : ∀ i s, (f i s).length ≤ s.length)
    (step : ∀ {κ : Type} (j : κ → ι) {z v : κ → Bits},
      F (fun i => b (j i)) z (fun i => x (j i)) →
      F (fun i => b (j i)) z v →
      F (fun i => b (j i)) z (fun i => f (j i) (v i))) :
    F b x (fun i => (f i)^[n i] (u i)) := by
  refine count.scan (s := fun i k => (f i)^[k] (u i)) a ?_ ?_
  · exact Small.mono (a.dst.sub (fun j : Ix n => j.val.1))
      (fun j => cursor_bound (le j.val.1) j.val.2 _)
  intro κ j k z _ src _ state
  exact (step j src state).congr fun i => (Function.iterate_succ_apply' _ _ _).symm

namespace Body

theorem takeQ_bound (s : Bits) : (WG.Valid.takeQ s).length ≤ s.length := by
  by_cases h : WG.Valid.takeQ s = []
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨q,e⟩ := (WG.Valid.takeQ_spec s _ h).mp rfl
  have eq := congrArg List.length e
  rw [List.length_append] at eq
  omega

theorem consume_eq (d : ℕ) : WG.Valid.consume d = WG.Valid.takeQ^[d*d] :=
  (Function.iterate_mul WG.Valid.takeQ d d).symm

theorem advance_bound (d : ℕ) (s : Bits) : (WG.Valid.advance d s).length ≤ s.length := by
  rw [WG.Valid.advance, consume_eq]
  split
  · exact (cursor_bound takeQ_bound _ _).trans (by simp)
  · exact le_rfl

end Body

theorem F.consumeQ (a : F b x u) : F b x (fun i => WG.Valid.takeQ (u i)) := by
  have p := a.eat
  have m := p.snd.eat
  have den := m.snd.eat
  exact (p.fst.goodCheck m.fst den.fst).branch den.snd (F.const a.src [])

/-- Each matrix consumes exactly d² scalar slots. With an invalid input the
remaining cursor may become empty, or stop advancing. Both loops remain
bounded, independently of any successful decoding. -/
theorem F.bodyCheck (d0 : F b x (fun i => un (d i))) (a : F b x u) :
    F b x (fun i => [WG.Valid.checkBody (d i) (u i)]) := by
  have rows : F b x (fun i => (WG.Valid.advance (d i))^[(u i).length] (u i)) := by
    refine a.length.iterateCursor a (fun i => WG.Valid.advance (d i))
      (fun i => Body.advance_bound (d i)) ?_
    intro κ j z v src pos
    have count := (d0.mul d0).weaken j src
    have next := count.iterateCursor pos.tail (fun _ => WG.Valid.takeQ)
      (fun _ => Body.takeQ_bound) (by intro σ l r w _ cur; exact cur.consumeQ)
    exact (pos.head.branch next pos).congr fun i => by rw [WG.Valid.advance, Body.consume_eq]
  refine (a.head.branch rows.singleFalse (F.const a.src [false])).congr fun i => ?_
  unfold WG.Valid.checkBody
  cases (u i).headD false <;> rfl

#print axioms cursor_bound
#print axioms F.iterateCursor
#print axioms Body.takeQ_bound
#print axioms Body.consume_eq
#print axioms Body.advance_bound
#print axioms F.consumeQ
#print axioms F.bodyCheck
end FastLaw.TM
