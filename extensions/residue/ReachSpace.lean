import HalfReach

namespace FastLaw.Residue

variable {M : Type*} [Fintype M] {a : ℕ}

abbrev pairCount (M : Type*) [Fintype M] := Fintype.card M * Fintype.card M
abbrev Pairs (M : Type*) [Fintype M] := Fin (pairCount M) ≃ M × M

/-- Pair counters can use two base-N digits. The caller may supply
an indexing scheme for the monoid that suits its representation. -/
def pairIndex (e : Fin (Fintype.card M) ≃ M) : Pairs M :=
  finProdFinEquiv.symm.trans (e.prodCongr e)

/-- All pending information for a call. Counters count down. In a pending
call the required factor is recovered from the pair counter. -/
inductive Frame (a : ℕ) (M : Type*) [Fintype M] where
  | start (X : M)
  | leaf (X : M) (i : Fin (a+1))
  | scan (X : M) (i : Fin (pairCount M+1))
  | right (X : M) (i : Fin (pairCount M))

variable [Monoid M] {A : Fin a → M} {e : Pairs M}

/-- Depth-first evaluation. The last index is the peak number of live
frames. Falling through a counter or changing state reuses the top frame.
A lower-level call keeps its caller and returns just a Boolean. -/
inductive Eval (A : Fin a → M) (e : Pairs M) : ℕ → Frame a M → Bool → ℕ → Prop where
  | zero {X b h} : Eval A e 0 (.leaf X (Fin.last a)) b h → Eval A e 0 (.start X) b h
  | empty {X} : Eval A e 0 (.leaf X 0) false 1
  | found {X} {i : Fin a} : A i = X → Eval A e 0 (.leaf X i.succ) true 1
  | next {X b h} {i : Fin a} : A i ≠ X → Eval A e 0 (.leaf X i.castSucc) b h →
      Eval A e 0 (.leaf X i.succ) b h
  | hit {X k h} : Eval A e k (.start X) true h → Eval A e (k+1) (.start X) true (h+1)
  | search {X k b h g} : Eval A e k (.start X) false h →
      Eval A e (k+1) (.scan X (Fin.last (pairCount M))) b g →
      Eval A e (k+1) (.start X) b (max (h+1) g)
  | exhausted {X k} : Eval A e (k+1) (.scan X 0) false 1
  | skip {X k b h} {i : Fin (pairCount M)} :
      (e i).1 * (e i).2 ≠ X → Eval A e (k+1) (.scan X i.castSucc) b h →
      Eval A e (k+1) (.scan X i.succ) b h
  | miss {X k b h g} {i : Fin (pairCount M)} :
      (e i).1 * (e i).2 = X → Eval A e k (.start (e i).1) false h →
      Eval A e (k+1) (.scan X i.castSucc) b g →
      Eval A e (k+1) (.scan X i.succ) b (max (h+1) g)
  | test {X k b h g} {i : Fin (pairCount M)} :
      (e i).1 * (e i).2 = X → Eval A e k (.start (e i).1) true h →
      Eval A e (k+1) (.right X i) b g →
      Eval A e (k+1) (.scan X i.succ) b (max (h+1) g)
  | accept {X k h} {i : Fin (pairCount M)} :
      Eval A e k (.start (e i).2) true h → Eval A e (k+1) (.right X i) true (h+1)
  | resume {X k b h g} {i : Fin (pairCount M)} :
      Eval A e k (.start (e i).2) false h → Eval A e (k+1) (.scan X i.castSucc) b g →
      Eval A e (k+1) (.right X i) b (max (h+1) g)

theorem Eval.height {k h : ℕ} {f : Frame a M} {b : Bool} (run : Eval A e k f b h) :
    1 ≤ h ∧ h ≤ k+1 := by
  induction run <;> omega

theorem Eval.total (A : Fin a → M) (e : Pairs M) (k : ℕ) (X : M) :
    ∃ b h, Eval A e k (.start X) b h := by
  induction k generalizing X with
  | zero =>
    have leaf (i : Fin (a+1)) : ∃ b h, Eval A e 0 (.leaf X i) b h := by
      induction i using Fin.induction with
      | zero => exact ⟨_,_,.empty⟩
      | succ i ih =>
        by_cases v : A i = X
        · exact ⟨_,_,.found v⟩
        · obtain ⟨_,_,r⟩ := ih
          exact ⟨_,_,.next v r⟩
    obtain ⟨_,_,r⟩ := leaf (Fin.last a)
    exact ⟨_,_,.zero r⟩
  | succ k ih =>
    obtain ⟨_ | _,_,r⟩ := ih X
    · have scan (i : Fin (pairCount M+1)) :
          ∃ b h, Eval A e (k+1) (.scan X i) b h := by
        induction i using Fin.induction with
        | zero => exact ⟨_,_,.exhausted⟩
        | succ i prev =>
          obtain ⟨_,_,z⟩ := prev
          by_cases v : (e i).1 * (e i).2 = X
          · obtain ⟨_ | _,_,s⟩ := ih (e i).1
            · exact ⟨_,_,.miss v s z⟩
            · obtain ⟨_ | _,_,t⟩ := ih (e i).2
              · exact ⟨_,_,.test v s (.resume t z)⟩
              · exact ⟨_,_,.test v s (.accept t)⟩
          · exact ⟨_,_,.skip v z⟩
      obtain ⟨_,_,q⟩ := scan (Fin.last _)
      exact ⟨_,_,.search r q⟩
    · exact ⟨_,_,.hit r⟩

variable [DecidableEq M]

private def valid (A : Fin a → M) (e : Pairs M) (k : ℕ) (X : M) (i : Fin (pairCount M)) :=
  (e i).1 * (e i).2 = X ∧ reach A k (e i).1 = true ∧ reach A k (e i).2 = true

private def expected (A : Fin a → M) (e : Pairs M) (k : ℕ) : Frame a M → Prop
  | .start X => reach A k X = true
  | .leaf X t => ∃ i, i.val < t.val ∧ A i = X
  | .scan X t => ∃ i, i.val < t.val ∧ valid A e (k-1) X i
  | .right X t => reach A (k-1) (e t).2 = true ∨ ∃ i, i.val < t.val ∧ valid A e (k-1) X i

private theorem split_last {n : ℕ} (P : Fin n → Prop) (i : Fin n) :
    (∃ j, j.val < i.succ.val ∧ P j) ↔ P i ∨ ∃ j, j.val < i.castSucc.val ∧ P j := by
  change (∃ j, j.val < i.val + 1 ∧ P j) ↔ P i ∨ ∃ j, j.val < i.val ∧ P j
  constructor
  · rintro ⟨j,h,p⟩
    by_cases same : j = i
    · exact .inl (same ▸ p)
    · exact .inr ⟨j,by omega,p⟩
  · rintro (p | ⟨j,h,p⟩)
    · exact ⟨i,by omega,p⟩
    · exact ⟨j,by omega,p⟩

private theorem last_pair (A : Fin a → M) (e : Pairs M) (k : ℕ) (X : M) :
    (∃ i, i.val < (Fin.last (pairCount M)).val ∧ valid A e k X i) ↔
      ∃ U V, U * V = X ∧ reach A k U = true ∧ reach A k V = true := by
  constructor
  · rintro ⟨i,_,p⟩
    exact ⟨_,_,p⟩
  · rintro ⟨U,V,p⟩
    refine ⟨e.symm (U,V),(e.symm (U,V)).isLt,?_⟩
    simpa only [valid,Equiv.apply_symm_apply] using p

set_option maxHeartbeats 700000 in
private theorem eval_spec {k h : ℕ} {f : Frame a M} {b : Bool} (run : Eval A e k f b h) :
    b = true ↔ expected A e k f := by
  induction run with
  | zero _ ih =>
    simp only [expected,reach_zero] at ih ⊢
    exact ih.trans ⟨fun ⟨i,_,p⟩ => ⟨i,p⟩,fun ⟨i,p⟩ => ⟨i,i.isLt,p⟩⟩
  | empty => simp [expected]
  | found p => rw [expected,split_last]; exact iff_of_true rfl (.inl p)
  | next p _ ih => rw [expected,split_last,or_iff_right p]; exact ih
  | hit _ ih => rw [expected,reach_succ]; exact iff_of_true rfl (.inl (ih.mp rfl))
  | search _ _ ih jh =>
    rw [expected] at ih
    rw [expected,reach_succ,or_iff_right (fun h => Bool.false_ne_true (ih.mpr h))]
    exact jh.trans (last_pair _ _ _ _)
  | exhausted => simp [expected]
  | skip p _ ih =>
    rw [expected,split_last,or_iff_right (fun h => p h.1)]
    exact ih
  | miss _ _ _ ih jh =>
    rw [expected,split_last,or_iff_right (fun h => Bool.false_ne_true (ih.mpr h.2.1))]
    exact jh
  | test p _ _ ih jh =>
    rw [expected,split_last]
    refine jh.trans (or_congr ?_ Iff.rfl)
    exact ⟨fun q => ⟨p,ih.mp rfl,q⟩,fun h => h.2.2⟩
  | accept _ ih => exact iff_of_true rfl (.inl (ih.mp rfl))
  | resume _ _ ih jh =>
    rw [expected] at ih
    rw [expected,Nat.add_sub_cancel,or_iff_right (fun h => Bool.false_ne_true (ih.mpr h))]
    exact jh

theorem Eval.correct {k h : ℕ} {X : M} {b : Bool} (run : Eval A e k (.start X) b h) :
    b = reach A k X := Bool.eq_iff_iff.mpr (eval_spec run)

theorem eval_space (A : Fin a → M) (e : Pairs M) (k : ℕ) (X : M) :
    ∃ h, Eval A e k (.start X) (reach A k X) h ∧ h ≤ k+1 ∧
      h*frameBits a (Fintype.card M) + k.size ≤ stackBits a (Fintype.card M) k := by
  obtain ⟨b,h,r⟩ := Eval.total A e k X
  have bh := r.height.2
  have eq := r.correct
  rw [eq] at r
  exact ⟨h,r,bh,Nat.add_le_add_right (Nat.mul_le_mul_right _ bh) _⟩

#print axioms Eval.height
#print axioms Eval.total
#print axioms Eval.correct
#print axioms eval_space

end FastLaw.Residue
