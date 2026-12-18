import SlimStep
import CounterCompile

namespace FastLaw.TM.Slim
open FastLaw.TM.Search (Game fork tip)
open WG.Tape WG.Input WG.Gen

theorem empty_tag (a : Idx) : (body a).isEmpty = true ↔ ∃ i, a = Sum.inl i := by
  cases a <;> simp [body,code,duo]
  intro h
  have := congrArg List.length h
  rw [digits_len,List.length_nil] at this
  omega

theorem full_tag (a : Idx) : (body a).isEmpty = false ↔ ∃ r, a = Sum.inr r := by
  cases a <;> simp [body,code,duo]
  intro h
  have := congrArg List.length h
  rw [digits_len,List.length_nil] at this
  omega

theorem compiler : game.Linear := by
  refine ⟨sized,?_⟩
  let a : game.Full → Idx := fun p => p.val.1
  let v : game.Full → Bits := fun p => p.val.2
  let x := fun p : game.Full => game.addr (a p) (v p)
  let b := fun p => game.cost (a p)
  have len : Sized b v := (sized.dst.number.sub a).mono fun i => i.property.le
  have whole := V.refl ((fits_key.sub a).duo len)
  have view : V b x (fun i => duo (data (a i)).bits (body (a i))) :=
    whole.fst.congr fun i => key_eq _
  have raw := view.fst
  have extra := view.snd
  have guess := whole.snd
  refine extra.isEmpty.ite ?_ ?_
  · let D := {p : game.Full // (body (a p)).isEmpty = true}
    have e (p : D) := (empty_tag _).mp p.property
    choose j hj using e
    have budget : (fun p : D => b p.val) = (fun p => (j p).budget) := by
      funext p
      unfold b
      rw [hj p]; rfl
    have r := raw.sub (fun p : D => p.val)
    have g := guess.sub (fun p : D => p.val)
    rw [budget] at r g
    have s : V (fun p => (j p).budget) (fun p => x p.val) (fun p => (j p).bits) :=
      r.congr fun p => by rw [hj p];rfl
    have eq : (fun p : D => game.finish (a p.val) (v p.val)) =
        (fun p => finishNode (Sum.inl (j p)) (v p.val)) := by
      funext p
      rw [hj p];rfl
    change V (fun p : D => b p.val) (fun p => x p.val) (fun p => game.finish (a p.val) (v p.val))
    rw [budget,eq]
    apply initial_step j s g
    intro p
    have h : (v p.val).length = game.size (a p.val) := p.val.property
    rw [hj p] at h
    exact h
  · let D := {p : game.Full // (body (a p)).isEmpty = false}
    have e (p : D) := (full_tag _).mp p.property
    choose j hj using e
    have budget : (fun p : D => b p.val) = (fun p => (j p).data.budget) := by
      funext p
      unfold b
      rw [hj p];rfl
    have r := raw.sub (fun p : D => p.val)
    have g := guess.sub (fun p : D => p.val)
    have k := extra.sub (fun p : D => p.val)
    rw [budget] at r g k
    have s : V (fun p => (j p).data.budget) (fun p => x p.val) (fun p => (j p).data.bits) :=
      r.congr fun p => by rw [hj p];rfl
    have c : V (fun p => (j p).data.budget) (fun p => x p.val) (fun p => code (j p)) :=
      k.congr fun p => by rw [hj p];rfl
    have eq : (fun p : D => game.finish (a p.val) (v p.val)) =
        (fun p => finishNode (Sum.inr (j p)) (v p.val)) := by
      funext p
      rw [hj p];rfl
    change V (fun p : D => b p.val) (fun p => x p.val) (fun p => game.finish (a p.val) (v p.val))
    rw [budget,eq]
    apply inner_step j s c g
    intro p
    have h : (v p.val).length = game.size (a p.val) := p.val.property
    rw [hj p] at h
    exact h

theorem canonical :
    ∃ (p : Op) (L : Case → ℕ), Lin Case.budget L ∧ ∀ i : Case,
      BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)]) :=
  game.linear_compile correct compiler Sum.inl (z:=Case.bits)
    ((V.refl Case.rawFits).pair (V.const Case.rawFits []))
    (fun i => 64*(count i+1)) (by
      intro j i _ e
      exact (key_length i).trans_eq (by rw [e]; rfl)) stack_size

#print axioms compiler
#print axioms canonical
end FastLaw.TM.Slim
