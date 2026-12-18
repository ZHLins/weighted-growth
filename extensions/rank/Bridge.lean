import LocalFinite

namespace FastLaw.TM.Bridge
open FastLaw.Hom Module
variable {d a r m : ℕ} {ι : Type}

/-- A finite list of choices of outer factors.  The middle matrix may
vary freely, and it need not itself be a word in the generators. -/
def Covered (A : Fin a → Mat ℚ d)
    (C : ι → Matrix (Fin d) (Fin r) ℚ) (R : ι → Matrix (Fin r) (Fin d) ℚ) : Prop :=
  ∀ X ∈ Subsemigroup.closure (Set.range A), ∃ i, ∃ Y : Mat ℚ r, X = C i * Y * R i

/-- Positive words, including single letters, admit the first-column
and last-row factors of their two endpoints. -/
theorem endpoints (A : Fin a → Mat ℚ d)
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, A i = C i * R i) :
    Covered A (fun t : Fin a × Fin a => C t.1) (fun t => R t.2) := by
  intro X hx
  induction hx using Subsemigroup.closure_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨(i,i),1,by simp [fac]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨i,j⟩,U,rfl⟩ := hx
    obtain ⟨⟨k,l⟩,V,rfl⟩ := hy
    exact ⟨(i,l),U * R j * C k * V,by simp only [Matrix.mul_assoc]⟩

/-- Substitution of rectangular outer factors preserves homogeneity. -/
theorem restrict_mono (C : Matrix (Fin d) (Fin r) ℚ) (R : Matrix (Fin r) (Fin d) ℚ)
    (t : Sym (Slot d) m) :
    (fun Y : Mat ℚ r => mono t (C * Y * R)) ∈ space ℚ r m := by
  have h : ∀ p : Multiset (Slot d),
      (fun Y : Mat ℚ r => (p.map (coord (C*Y*R))).prod) ∈ space ℚ r p.card := by
    intro p
    induction p using Multiset.induction_on with
    | empty => simp only [Multiset.map_zero,Multiset.prod_zero]; exact constant _
    | cons a p ih =>
      obtain ⟨i,j⟩ := a
      simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
      rw [Nat.add_comm p.card]
      exact multiply (LocalCut.slice_entry C R i j) ih
  simpa only [Sym.card_coe,mono] using h (t : Multiset (Slot d))

def block (m : ℕ) (C : Matrix (Fin d) (Fin r) ℚ) (R : Matrix (Fin r) (Fin d) ℚ) :
    Module.Dual ℚ (space ℚ r m) →ₗ[ℚ] Vec d m where
  toFun F := fun t => F ⟨_,restrict_mono C R t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype ι]
def combine (m : ℕ)
    (C : ι → Matrix (Fin d) (Fin r) ℚ) (R : ι → Matrix (Fin r) (Fin d) ℚ) :
    (ι → Module.Dual ℚ (space ℚ r m)) →ₗ[ℚ] Vec d m where
  toFun F := ∑ i, block m (C i) (R i) (F i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

theorem combine_rank (m : ℕ)
    (C : ι → Matrix (Fin d) (Fin r) ℚ) (R : ι → Matrix (Fin r) (Fin d) ℚ) :
    finrank ℚ (LinearMap.range (combine m C R)) ≤ Fintype.card ι * bound r m := by
  let _ := Hom.finite ℚ r m
  apply (combine m C R).finrank_range_le.trans
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left _ ((project r m).finrank_le_finrank_of_injective
    (projectInjective r m) |>.trans_eq (vecSize r m))

theorem rank_from_factors
    {C : ι → Matrix (Fin d) (Fin r) ℚ} {R : ι → Matrix (Fin r) (Fin d) ℚ}
    (m : ℕ) (B : List (Mat ℚ d))
    (sub : ∀ X ∈ B, ∃ i, ∃ Y : Mat ℚ r, X = C i * Y * R i) :
    finrank ℚ (pool m B) ≤ Fintype.card ι * bound r m := by
  classical
  have le : pool m B ≤ LinearMap.range (combine m C R) := by
    apply Submodule.span_le.mpr
    intro Y hY
    obtain ⟨X,hX,rfl⟩ := List.mem_map.mp hY
    obtain ⟨i,U,rfl⟩ := sub X hX
    refine ⟨fun j => if j = i then sample m U else 0,?_⟩
    change (∑ j, block m (C j) (R j) (if j = i then sample m U else 0)) = _
    rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
      rfl
    · intro j _ ne
      rw [ite_eq_right ne,map_zero]
    · simp
  exact (Submodule.finrank_mono le).trans (combine_rank m C R)

theorem Covered.rank {A : Fin a → Mat ℚ d}
    {C : ι → Matrix (Fin d) (Fin r) ℚ} {R : ι → Matrix (Fin r) (Fin d) ℚ}
    (h : Covered A C R) (m : ℕ) (B : List (Mat ℚ d))
    (sub : ∀ X ∈ B, X ∈ Subsemigroup.closure (Set.range A)) :
    finrank ℚ (pool m B) ≤ Fintype.card ι * bound r m :=
  rank_from_factors (C:=C) (R:=R) m B (fun X hx => h X (sub X hx))

#print axioms endpoints
#print axioms restrict_mono
#print axioms combine_rank
#print axioms rank_from_factors
#print axioms Covered.rank
end FastLaw.TM.Bridge
