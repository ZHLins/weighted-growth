import ReachStep

namespace FastLaw.Residue

variable {M : Type*} [Fintype M] [Monoid M] {a K : ℕ}

private def dataPart : State a M → Option Bool × Frame a M × List (Frame a M)
  | .run f t => (none,f,t)
  | .ret b t => (some b,.start 1,t)

private theorem data_inj : Function.Injective (dataPart (a := a) (M := M)) := by
  intro x y
  cases x <;> cases y <;> simp [dataPart]

private theorem tail_bound (s : {s : State a M // Room K s}) :
    (dataPart s.val).2.2.length < K+1 := by
  obtain ⟨s,p⟩ := s
  cases s <;> exact Nat.lt_succ_of_le p

private def buffer (K : ℕ) (u : List (Frame a M)) (i : Fin (K+1)) : Frame a M :=
  u[i.val]?.getD (.start 1)

private theorem buffer_eq {u v : List (Frame a M)} (h : u.length ≤ K+1)
    (l : u.length = v.length) (eq : buffer K u = buffer K v) : u = v := by
  apply List.ext_getElem l
  intro i hu hv
  have p := congrFun eq ⟨i,hu.trans_le h⟩
  change u[i]?.getD (.start 1) = v[i]?.getD (.start 1) at p
  rw [List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv] at p
  exact p

private def prefixed (K : ℕ) :
    {s : State a M // Room K s} ↪ Option Bool × ((Fin (K+1) → Frame a M) × Fin (K+1)) where
  toFun s := ((dataPart s.val).1,buffer K ((dataPart s.val).2.1 :: (dataPart s.val).2.2),
    ⟨(dataPart s.val).2.2.length,tail_bound s⟩)
  inj' := by
    intro s t p
    apply Subtype.ext
    apply data_inj
    simp only [Prod.mk.injEq,Fin.mk.injEq] at p
    have st := buffer_eq (K := K) (by rw [List.length_cons]; exact tail_bound s)
      (by rw [List.length_cons,List.length_cons,p.2.2]) p.2.1
    rw [List.cons.injEq] at st
    exact Prod.ext p.1 (Prod.ext st.1 st.2)

/-- Three finite-control modes (running, returning false, returning true)
and a bounded data array. During a return the active slot is padding. -/
def stateCode (index : Fin (Fintype.card M) ≃ M) (a K : ℕ) :
    {s : State a M // Room K s} ↪
      Option Bool × (Fin (stackBits a (Fintype.card M) K) → Bool) :=
  (prefixed K).trans ((Function.Embedding.refl _).prodMap (stackCode index a K))

theorem stateCode_injective (index : Fin (Fintype.card M) ≃ M) (a K : ℕ) :
    Function.Injective (stateCode index a K) := (stateCode index a K).injective

variable [DecidableEq M]

private theorem stopped (A : Fin a → M) (e : Pairs M) (K : ℕ) (b : Bool) (j : ℕ) :
    (step A e K)^[j] (.ret b []) = .ret b [] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih]; rfl

theorem terminal_iff (A : Fin a → M) (e : Pairs M) (K : ℕ) (X : M) (b : Bool) :
    (∃ n : ℕ, (step A e K)^[n] (.run (.start X) []) = .ret b []) ↔ b = reach A K X := by
  obtain ⟨⟨j,r⟩,_⟩ := solve A e K X
  constructor
  · rintro ⟨n,h⟩
    have q : (step A e K)^[j+n] (.run (.start X) []) = .ret b [] := by
      rw [Function.iterate_add_apply,h,stopped]
    rw [Nat.add_comm,Function.iterate_add_apply,r,stopped,State.ret.injEq] at q
    exact q.1.symm
  · rintro rfl
    exact ⟨j,r⟩

theorem step_iff (A : Fin a → M) (e : Pairs M) (K : ℕ) (X : M) :
    (∃ n : ℕ, (step A e K)^[n] (.run (.start X) []) = .ret true []) ↔
      ∃ u : List (Fin a), u ≠ [] ∧ u.length ≤ 2^K ∧ (u.map A).prod = X := by
  rw [terminal_iff,eq_comm,reach_iff]

#print axioms stateCode_injective
#print axioms terminal_iff
#print axioms step_iff

end FastLaw.Residue
