import MinorHeight
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Sym.Card

namespace FastLaw

variable {ι α κ : Type*}

/-- Ordered homogeneous coordinates, including the empty product in degree zero. -/
def tensorLift (m : ℕ) (x : α → ℚ) (f : Fin m → α) : ℚ :=
  ∏ i, x (f i)

private def forgetOrder (m : ℕ) (f : Fin m → α) : Sym α m :=
  ⟨(List.ofFn f : Multiset α), by simp⟩

private theorem forgetOrder_surj (m : ℕ) :
    Function.Surjective (forgetOrder (α := α) m) := by
  rintro ⟨s, h⟩
  have len : s.toList.length = m := (Multiset.length_toList _).trans h
  cases len
  refine ⟨s.toList.get, Sym.ext ?_⟩
  change (List.ofFn s.toList.get : Multiset α) = s
  rw [List.ofFn_get, Multiset.coe_toList]

private theorem tensor_eq_pullback (m : ℕ) (v : ι → α → ℚ) :
    (fun i => tensorLift m (v i)) =
      LinearMap.funLeft ℚ ℚ (forgetOrder m) ∘
        (fun i (t : Sym α m) => ((t : Multiset α).map (v i)).prod) := by
  funext i f
  change (∏ j, v i (f j)) = ((List.ofFn f : Multiset α).map (v i)).prod
  rw [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Repetition of monomial coordinates changes no linear dependence, even for
an infinite family or an infinite base alphabet. -/
theorem tensor_sym_iff (m : ℕ) (v : ι → α → ℚ) :
    LinearIndependent ℚ (fun i => tensorLift m (v i)) ↔
      LinearIndependent ℚ (fun i (t : Sym α m) => ((t : Multiset α).map (v i)).prod) := by
  rw [tensor_eq_pullback]
  exact ⟨LinearIndependent.of_comp _, fun h => h.map' _ (LinearMap.ker_eq_bot.mpr
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ _ (forgetOrder_surj m)))⟩

variable [Fintype α]

/-- The polynomial kernel evaluated on a finite-dimensional family. -/
def gramPow (m : ℕ) (v : ι → α → ℚ) : Matrix ι ι ℚ :=
  Matrix.of fun i j => (∑ t, v i t * v j t)^m

theorem gram_tensor (m : ℕ) (v : ι → α → ℚ) :
    gramPow m v = (Matrix.of fun i => tensorLift m (v i)) *
      (Matrix.of fun i => tensorLift m (v i)).transpose := by
  ext i j
  simp only [gramPow, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    tensorLift, Fintype.sum_pow, Finset.prod_mul_distrib]

variable [Fintype ι]

theorem gram_rank_tensor (m : ℕ) (v : ι → α → ℚ) :
    (gramPow m v).rank = Set.finrank ℚ (Set.range (fun i => tensorLift m (v i))) := by
  rw [gram_tensor, Matrix.rank_self_mul_transpose, Matrix.rank_eq_finrank_span_row]
  rfl

/-- Rank is exactly the dimension of the span of the unordered monomials. -/
theorem gram_rank_sym (m : ℕ) (v : ι → α → ℚ) :
    (gramPow m v).rank = Set.finrank ℚ (Set.range
      (fun i (t : Sym α m) => ((t : Multiset α).map (v i)).prod)) := by
  rw [gram_rank_tensor, tensor_eq_pullback, Set.range_comp, Set.finrank, Set.finrank,
    ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ (LinearMap.funLeft_injective_of_surjective ℚ ℚ _
    (forgetOrder_surj m)) _).finrank_eq.symm

theorem gram_rank_le (m : ℕ) (v : ι → α → ℚ) :
    (gramPow m v).rank ≤ (Fintype.card α + m - 1).choose m := by
  classical
  rw [gram_rank_sym, Set.finrank, ← Sym.card_sym_eq_choose, ← Module.finrank_pi ℚ]
  exact Submodule.finrank_le _

theorem gram_rank_matrix_le {d : ℕ} (m : ℕ) (v : ι → Fin d × Fin d → ℚ) :
    (gramPow m v).rank ≤ WG.Fixed.bound d m := by
  refine (gram_rank_le m v).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.choose_le_choose m (Nat.sub_le _ _)

variable [DecidableEq ι]

theorem gram_det_iff (m : ℕ) (v : ι → α → ℚ) :
    (gramPow m v).det ≠ 0 ↔ LinearIndependent ℚ (fun i => tensorLift m (v i)) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    gram_rank_tensor, linearIndependent_iff_card_eq_finrank_span, eq_comm]

theorem gram_det_sym_iff (m : ℕ) (v : ι → α → ℚ) :
    (gramPow m v).det ≠ 0 ↔
      LinearIndependent ℚ (fun i (t : Sym α m) => ((t : Multiset α).map (v i)).prod) :=
  (gram_det_iff m v).trans (tensor_sym_iff m v)

/-- All principal minors of a nonsingular kernel matrix are nonsingular.
This includes every prefix in every ordering. -/
theorem gram_principal_ne [Fintype κ] [DecidableEq κ] {m : ℕ} {v : ι → α → ℚ}
    (h : (gramPow m v).det ≠ 0) (f : κ → ι) (hf : Function.Injective f) :
    ((gramPow m v).submatrix f f).det ≠ 0 :=
  (gram_det_iff m (v ∘ f)).mpr (((gram_det_iff m v).mp h).comp f hf)

/-- The integer kernel used for exact elimination implements the same test. -/
theorem gramInt_det_iff {d : ℕ} (m : ℕ) (X : ι → Matrix (Fin d) (Fin d) ℤ) :
    (Matrix.of (fun i j => gramEntry (X i) (X j) m)).det ≠ 0 ↔
      LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
        ((t : Multiset (Fin d × Fin d)).map (fun p => (X i p.1 p.2 : ℚ))).prod) := by
  let v : ι → Fin d × Fin d → ℚ := fun i p => (X i p.1 p.2 : ℚ)
  have cast : (Int.castRingHom ℚ).mapMatrix (Matrix.of
      (fun i j => gramEntry (X i) (X j) m)) = gramPow m v := by
    ext i j
    simp [gramEntry, gramPow, v]
  rw [← gram_det_sym_iff m v, ← cast, ← RingHom.map_det]
  simp

theorem gramInt_principal_ne [Fintype κ] [DecidableEq κ] {m d : ℕ}
    {X : ι → Matrix (Fin d) (Fin d) ℤ}
    (h : (Matrix.of (fun i j => gramEntry (X i) (X j) m)).det ≠ 0)
    (f : κ → ι) (hf : Function.Injective f) :
    ((Matrix.of (fun i j => gramEntry (X i) (X j) m)).submatrix f f).det ≠ 0 :=
  (gramInt_det_iff m (X ∘ f)).mpr (((gramInt_det_iff m X).mp h).comp f hf)

end FastLaw

#print axioms FastLaw.tensor_sym_iff
#print axioms FastLaw.gram_rank_sym
#print axioms FastLaw.gram_rank_le
#print axioms FastLaw.gram_rank_matrix_le
#print axioms FastLaw.gram_det_iff
#print axioms FastLaw.gram_det_sym_iff
#print axioms FastLaw.gram_principal_ne
#print axioms FastLaw.gramInt_det_iff
#print axioms FastLaw.gramInt_principal_ne
