import Bridge

namespace FastLaw.TM.Bridge
open FastLaw.Hom Module
variable {d a r : ℕ} {ι : Type}

/-- A fixed left factor and a family of right factors closed under
right multiplication by generators up to a free middle matrix. -/
def Charts (A : Fin a → Mat ℚ d) (Z : Mat ℚ d)
    (C : Matrix (Fin d) (Fin r) ℚ) (R : ι → Matrix (Fin r) (Fin d) ℚ) : Prop :=
  (∃ j, ∃ Y : Mat ℚ r, Z = C * Y * R j) ∧
  ∀ j i, ∃ k, ∃ M : Mat ℚ r, R j * A i = M * R k

variable {A : Fin a → Mat ℚ d} {Z : Mat ℚ d}
    {C : Matrix (Fin d) (Fin r) ℚ} {R : ι → Matrix (Fin r) (Fin d) ℚ}

theorem Charts.word (h : Charts A Z C R) (w : List (Fin a)) :
    ∃ j, ∃ Y : Mat ℚ r, Z * (w.map A).prod = C * Y * R j := by
  induction w using List.reverseRecOn with
  | nil => simpa only [List.map_nil,List.prod_nil,mul_one] using h.1
  | append_singleton w i ih =>
    obtain ⟨j,Y,hw⟩ := ih
    obtain ⟨k,M,hm⟩ := h.2 j i
    refine ⟨k,Y * M,?_⟩
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,← mul_assoc,hw]
    simp only [Matrix.mul_assoc,hm]

theorem Charts.rank [Fintype ι] (h : Charts A Z C R) (m : ℕ) (B : List (Mat ℚ d))
    (sub : ∀ X ∈ B, ∃ w : List (Fin a), Z * (w.map A).prod = X) :
    finrank ℚ (pool m B) ≤ Fintype.card ι * bound r m := by
  apply rank_from_factors (C:=fun _ => C) (R:=R)
  intro X hx
  obtain ⟨w,rfl⟩ := sub X hx
  exact h.word w

/-- A factorized generator resets the right factor regardless of the
current chart. The remaining generators only need transitions. -/
theorem charts_of_split (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (R : ι → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → ∃ j, ∃ L : Matrix (Fin d) (Fin r) ℚ, A i = L * R j)
    (tr : ∀ j i, i ∈ B → ∃ k, ∃ M : Mat ℚ r, R j * A i = M * R k)
    (C : Matrix (Fin d) (Fin r) ℚ) (j : ι) :
    Charts A (C * R j) C R := by
  refine ⟨⟨j,1,by simp⟩,?_⟩
  intro u i
  by_cases hi : i ∈ B
  · exact tr u i hi
  obtain ⟨k,L,hk⟩ := fac i hi
  exact ⟨k,R u * L,by rw [hk,Matrix.mul_assoc]⟩

theorem charts_of_factors (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ)
    (R : ι → Matrix (Fin r) (Fin d) ℚ) (idx : Fin a → ι)
    (fac : ∀ i, i ∉ B → A i = C i * R (idx i))
    (tr : ∀ j i, i ∈ B → ∃ k, ∃ M : Mat ℚ r, R j * A i = M * R k)
    (i : Fin a) (hi : i ∉ B) : Charts A (A i) (C i) R := by
  rw [fac i hi]
  exact charts_of_split A B R (fun t ht => ⟨idx t,C t,fac t ht⟩) tr (C i) (idx i)

#print axioms Charts.word
#print axioms Charts.rank
#print axioms charts_of_split
#print axioms charts_of_factors
end FastLaw.TM.Bridge
