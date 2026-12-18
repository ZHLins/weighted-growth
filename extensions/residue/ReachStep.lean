import ReachCode

namespace FastLaw.Residue

variable {M : Type*} [Fintype M] {a : ℕ}

/-- The active frame and the suspended callers, or a single Boolean
return value with its continuation. The head of the list is the caller. -/
inductive State (a : ℕ) (M : Type*) [Fintype M] where
  | run (f : Frame a M) (tail : List (Frame a M))
  | ret (b : Bool) (tail : List (Frame a M))

def Room (K : ℕ) : State a M → Prop
  | .run _ t => t.length ≤ K
  | .ret _ t => t.length ≤ K

variable [Monoid M] [DecidableEq M] {A : Fin a → M} {e : Pairs M} {K : ℕ}

/-- One deterministic stack instruction. Each push retains a single caller.
Counter decrements replace the active frame. Return instructions pop the
caller and branch on the one-bit answer. Terminal configurations stutter.
Products and index lookup are operations of this abstract machine. -/
def step (A : Fin a → M) (e : Pairs M) (K : ℕ) : State a M → State a M
  | .run (.start X) t =>
    if t.length < K then .run (.start X) (.start X :: t)
    else .run (.leaf X (Fin.last a)) t
  | .run (.leaf X j) t =>
    Fin.cases (.ret false t) (fun i =>
      if A i = X then .ret true t else .run (.leaf X i.castSucc) t) j
  | .run (.scan X j) t =>
    Fin.cases (.ret false t) (fun i =>
      if (e i).1 * (e i).2 = X ∧ t.length < K then .run (.start (e i).1) (.scan X j :: t)
      else .run (.scan X i.castSucc) t) j
  | .run (.right X i) t =>
    if t.length < K then .run (.start (e i).2) (.right X i :: t)
    else .ret false t
  | .ret b [] => .ret b []
  | .ret b (.start X :: t) =>
    if b then .ret true t else .run (.scan X (Fin.last (pairCount M))) t
  | .ret b (.scan X j :: t) =>
    Fin.cases (.ret false t) (fun i =>
      if b then .run (.right X i) t else .run (.scan X i.castSucc) t) j
  | .ret b (.right X i :: t) =>
    if b then .ret true t else .run (.scan X i.castSucc) t
  | .ret b (.leaf _ _ :: t) => .ret b t

theorem step_room {s : State a M} (h : Room K s) : Room K (step A e K s) := by
  cases s with
  | run f t =>
    change t.length ≤ K at h
    cases f with
    | start | right =>
      rw [step]; split <;> simp only [Room,List.length_cons] <;> omega
    | leaf X j | scan X j =>
      cases j using Fin.cases with
      | zero => exact h
      | succ i =>
        simp only [step,Fin.cases_succ]
        split <;> simp only [Room,List.length_cons] <;> omega
  | ret b t =>
    change t.length ≤ K at h
    cases t with
    | nil => exact h
    | cons f t =>
      have ht : t.length ≤ K := (Nat.le_succ _).trans h
      cases f with
      | leaf => exact ht
      | start | right => cases b <;> exact ht
      | scan X j => cases j using Fin.cases <;> cases b <;> exact ht

theorem iterate_room (A : Fin a → M) (e : Pairs M) {s : State a M} (h : Room K s) (n : ℕ) :
    Room K ((step A e K)^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_room ih

/-- Finite execution under one fixed transition function. -/
def Path (A : Fin a → M) (e : Pairs M) (K : ℕ) (s t : State a M) :=
  ∃ n : ℕ, (step A e K)^[n] s = t

private theorem Path.single {s t : State a M} (h : step A e K s = t) : Path A e K s t :=
  ⟨1,h⟩

private theorem Path.trans {s t u : State a M} (h : Path A e K s t) (g : Path A e K t u) :
    Path A e K s u := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := g
  exact ⟨m+n,Function.iterate_add_apply ..⟩

private theorem Path.before {s t u : State a M} (h : Path A e K t u) (g : step A e K s = t) :
    Path A e K s u := (Path.single g).trans h

private theorem Path.after {s t u : State a M} (h : Path A e K s t) (g : step A e K t = u) :
    Path A e K s u := h.trans (Path.single g)

set_option maxHeartbeats 900000 in
theorem Eval.path {k h : ℕ} {f : Frame a M} {b : Bool} (run : Eval A e k f b h)
    (t : List (Frame a M)) (depth : t.length + k = K) :
    Path A e K (.run f t) (.ret b t) := by
  induction run generalizing t with
  | zero _ ih =>
    apply (ih t depth).before
    rw [step,ite_eq_right (by omega)]
  | empty => exact Path.single rfl
  | found p =>
    apply Path.single
    simp only [step,Fin.cases_succ,ite_eq_left p]
  | next p _ ih =>
    apply (ih t depth).before
    simp only [step,Fin.cases_succ,ite_eq_right p]
  | @hit X k h _ ih =>
    have sub := ih (.start X :: t) (by simp only [List.length_cons]; omega)
    apply (sub.after (u := .ret true t) rfl).before
    rw [step,ite_eq_left (by omega)]
  | @search X k b h g _ _ ih jh =>
    have sub := ih (.start X :: t) (by simp only [List.length_cons]; omega)
    apply (sub.trans ((jh t depth).before rfl)).before
    rw [step,ite_eq_left (by omega)]
  | exhausted => exact Path.single rfl
  | skip p _ ih =>
    apply (ih t depth).before
    simp only [step,Fin.cases_succ,p,false_and,ite_false]
  | @miss X k b h g i p _ _ ih jh =>
    have sub := ih (.scan X i.succ :: t) (by simp only [List.length_cons]; omega)
    apply (sub.trans ((jh t depth).before rfl)).before
    simp only [step,Fin.cases_succ,ite_eq_left (And.intro p (show t.length < K by omega))]
  | @test X k b h g i p _ _ ih jh =>
    have sub := ih (.scan X i.succ :: t) (by simp only [List.length_cons]; omega)
    apply (sub.trans ((jh t depth).before rfl)).before
    simp only [step,Fin.cases_succ,ite_eq_left (And.intro p (show t.length < K by omega))]
  | @accept X k h i _ ih =>
    have sub := ih (.right X i :: t) (by simp only [List.length_cons]; omega)
    apply (sub.after (u := .ret true t) rfl).before
    rw [step,ite_eq_left (by omega)]
  | @resume X k b h g i _ _ ih jh =>
    have sub := ih (.right X i :: t) (by simp only [List.length_cons]; omega)
    apply (sub.trans ((jh t depth).before rfl)).before
    rw [step,ite_eq_left (by omega)]

theorem solve (A : Fin a → M) (e : Pairs M) (K : ℕ) (X : M) :
    (∃ n : ℕ, (step A e K)^[n] (.run (.start X) []) = .ret (reach A K X) []) ∧
    ∀ j : ℕ, Room K ((step A e K)^[j] (.run (.start X) [])) := by
  obtain ⟨_,r,_⟩ := eval_space A e K X
  exact ⟨r.path [] (Nat.zero_add K),iterate_room A e (Nat.zero_le K)⟩

#print axioms step_room
#print axioms iterate_room
#print axioms Eval.path
#print axioms solve

end FastLaw.Residue
