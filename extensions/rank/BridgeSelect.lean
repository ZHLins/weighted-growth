import Bridge

namespace FastLaw.TM.Bridge
open FastLaw.Hom Module
variable {d s L N r : ℕ} {A : Fin s → Mat ℚ d}

/-- A rank bound is needed only for lists of reachable matrices. -/
def Cap (A : Fin s → Mat ℚ d) (L N : ℕ) : Prop :=
  ∀ B : List (Mat ℚ d), (∀ X ∈ B, X ∈ Subsemigroup.closure (Set.range A)) →
    finrank ℚ (pool L B) ≤ N

def Good (A : Fin s → Mat ℚ d) (L N : ℕ) (B : List (Mat ℚ d)) : Prop :=
  B.length ≤ N ∧ (∀ X ∈ B, X ∈ short A (N)) ∧
    Covers A L {x | x ∈ B}

theorem Cap.finish (cap : Cap A L N) {B : List (Mat ℚ d)}
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ short A B.length) (r : Ready A L B []) : Good A L N B := by
  have hb := len.trans (cap B fun _ h => shortMem A _ (shortB _ h))
  exact ⟨hb,fun Y hY => longer A (shortB Y hY) hb, done A r⟩

theorem Cap.run (cap : Cap A L N) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (correct : ∀ xs y, xs.length ≤ finrank ℚ (pool L xs) → (test xs y = true ↔ lift L y ∈ pool L xs))
    (k : ℕ) (B Q : List (Mat ℚ d))
    (fuel : Q.length + (N - finrank ℚ (pool L B))*s ≤ k)
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ short A B.length)
    (shortQ : ∀ Y ∈ Q, Y ∈ short A (B.length + 1))
    (r : Ready A L B Q) :
    Good A L N (run A L test k B Q) := by
  induction k generalizing B Q with
  | zero =>
    have q0 : Q.length = 0 := by omega
    have q := List.length_eq_zero_iff.mp q0
    subst Q
    exact cap.finish len shortB r
  | succ k ih =>
    cases Q with
    | nil => exact cap.finish len shortB r
    | cons X Q =>
      rw [run_cons]
      split
      next h =>
        rw [List.length_cons] at fuel
        exact ih B Q (by omega) len shortB
          (fun Y hY => shortQ Y (List.mem_cons_of_mem _ hY))
          (skipped A r ((correct _ _ len).mp h))
      next h =>
        have new : lift L X ∉ pool L B := fun t => h ((correct _ _ len).mpr t)
        have grow := poolGrowth B X new
        have last : finrank ℚ (pool L (X::B)) ≤ N := by
          apply cap
          intro Y hY
          rcases List.mem_cons.mp hY with rfl|old
          · exact shortMem A _ (shortQ _ List.mem_cons_self)
          exact shortMem A _ (shortB _ old)
        have hx := shortQ X List.mem_cons_self
        refine ih _ _ (fuelInsert A Q X fuel grow last) ?_ ?_ ?_ (retained A r)
        · rw [List.length_cons]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt len grow)
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_cons.mp hY with rfl | old
          · exact hx
          exact longer A (shortB _ old) (Nat.le_succ _)
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_append.mp hY with head|tail
          · exact nextShort A hx Y head
          exact longer A (shortQ _ (List.mem_cons_of_mem _ tail)) (Nat.le_succ _)

theorem Cap.start (cap : Cap A L N) {k : ℕ} (room : (N+1)*s ≤ k) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (correct : ∀ xs y, xs.length ≤ finrank ℚ (pool L xs) → (test xs y = true ↔ lift L y ∈ pool L xs)) :
    Good A L N (Hom.run A L test k [] (List.ofFn A)) := by
  apply cap.run test correct
  · apply le_trans _ room
    rw [List.length_ofFn,Nat.add_mul,one_mul,Nat.add_comm s]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right s (Nat.sub_le _ _)) _
  · exact Nat.zero_le _
  · simp
  · intro Y hY
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
    exact ⟨[i],by simp,by simp,by simp⟩
  · rintro X (h|⟨Y,h,_⟩)
    · exact .inl h
    · simp at h


variable {ι : Type} [Fintype ι]
  {C : ι → Matrix (Fin d) (Fin r) ℚ} {R : ι → Matrix (Fin r) (Fin d) ℚ}

/-- The original selector itself satisfies the improved bound. -/
theorem Covered.selected (cov : Covered A C R) (L : ℕ) :
    Good A L (Fintype.card ι * bound r L) (select A L (reject L)) := by
  by_cases e : Fintype.card ι * bound r L ≤ bound d L
  · exact Cap.start (A:=A) (L:=L) (cov.rank L)
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ e)) _ (reject_iff _)
  have t := Hom.selected A L _ (reject_iff _)
  exact ⟨t.1.trans (le_of_not_ge e),fun X hx =>
      longer A (t.2.1 X hx) (le_of_not_ge e),t.2.2⟩

def reduced (A : Fin s → Mat ℚ d) (L N : ℕ) :=
  Hom.run A L (reject L) ((N+1)*s) [] (List.ofFn A)

/-- The reachable rank bound also limits the number of queue removals. -/
theorem Covered.reduced_good (cov : Covered A C R) (L : ℕ) :
    Good A L (Fintype.card ι * bound r L) (reduced A L (Fintype.card ι * bound r L)) :=
  Cap.start (A:=A) (L:=L) (cov.rank L) le_rfl _ (reject_iff _)

theorem all_ranks (A : Fin s → Mat ℚ d)
    (C : Fin s → Matrix (Fin d) (Fin r) ℚ) (R : Fin s → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, A i = C i * R i) (L : ℕ) :
    Good A L (s*s*bound r L) (select A L (reject L)) := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using (endpoints A C R fac).selected L

theorem probe_bound (A : Fin s → Mat ℚ d)
    (C : Fin s → Matrix (Fin d) (Fin r) ℚ) (R : Fin s → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, A i = C i * R i) :
    (LocalCut.probes A r).length ≤ s*s*capacity r + 1 :=
  Nat.succ_le_succ (all_ranks A C R fac (degree r)).1

#print axioms Cap.run
#print axioms Cap.start
#print axioms Covered.selected
#print axioms Covered.reduced_good
#print axioms all_ranks
#print axioms probe_bound
end FastLaw.TM.Bridge
