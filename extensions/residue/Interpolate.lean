import MachineTime

namespace FastLaw.Box

open Hom Module

variable {d a m n : ℕ} {ι : Type}

theorem product_mem (s : Finset ι) (f : ι → Mat ℚ d → ℚ)
    (h : ∀ i, f i ∈ space ℚ d n) :
    (fun X => ∏ i ∈ s, f i X) ∈ space ℚ d (s.card * n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul]
    exact Hom.constant 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    rw [Nat.add_comm]
    exact multiply (h i) ih

theorem padding_mem (p : Slot d) (k : ℕ) :
    (fun X => coord X p ^ k) ∈ space ℚ d k := by
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one] using
    product_mem (n := 1) (Finset.univ : Finset (Fin k))
      (fun _ X => coord X p) (fun _ => entry p.1 p.2)

variable [Fintype ι]

/-- An unnormalised Lagrange polynomial, made homogeneous using the slot p. -/
def separator (m : ℕ) (p : Slot d) (q : ι → Slot d) (u : ι → Fin (n+1))
    (X : Mat ℚ d) : ℚ :=
  (∏ i, ∏ t ∈ Finset.univ.erase (u i), (coord X (q i) - (t.val : ℚ) * coord X p)) *
    coord X p ^ (m - Fintype.card ι * n)

theorem separator_mem (hm : Fintype.card ι * n ≤ m) (p : Slot d) (q : ι → Slot d)
    (u : ι → Fin (n+1)) : separator m p q u ∈ space ℚ d m := by
  have inner (i : ι) : (fun X : Mat ℚ d => ∏ t ∈ Finset.univ.erase (u i),
      (coord X (q i) - (t.val : ℚ) * coord X p)) ∈ space ℚ d n := by
    have h (t : Fin (n+1)) :
        (fun X : Mat ℚ d => coord X (q i) - (t.val : ℚ) * coord X p) ∈ space ℚ d 1 :=
      (space ℚ d 1).sub_mem (entry (q i).1 (q i).2)
        ((space ℚ d 1).smul_mem (t.val : ℚ) (entry p.1 p.2))
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (u i)), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, mul_one] using
      product_mem (Finset.univ.erase (u i)) _ h
  have h := multiply (product_mem Finset.univ _ inner)
    (padding_mem p (m - Fintype.card ι * n))
  rw [Finset.card_univ, Nat.add_sub_of_le hm] at h
  exact h

theorem independent (hm : Fintype.card ι * n ≤ m) (p : Slot d) (q : ι → Slot d)
    (X : (ι → Fin (n+1)) → Mat ℚ d) (hp : ∀ u, coord (X u) p = 1)
    (hq : ∀ u i, coord (X u) (q i) = ((u i).val : ℚ)) :
    LinearIndependent ℚ (fun u => sample m (X u)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c h u
  have hz := DFunLike.congr_fun h
    (⟨separator m p q u, separator_mem hm p q u⟩ : space ℚ d m)
  rw [LinearMap.sum_apply, LinearMap.zero_apply] at hz
  change ∑ v, c v * separator m p q u (X v) = 0 at hz
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u)] at hz
  · apply (mul_eq_zero.mp hz).resolve_right
    simp only [separator, hp, one_pow, mul_one, hq]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun t ht => ?_
    apply sub_ne_zero.mpr
    intro same
    exact (Finset.mem_erase.mp ht).1 (Fin.ext (Nat.cast_injective same.symm))
  · intro v _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    apply mul_eq_zero_of_right
    unfold separator
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ (v i)⟩)
    rw [hq, hp, mul_one, sub_self]

/-- A full box of independently prescribed entries gives a lower bound on
the number of matrices in every covering list, even with repetitions. -/
theorem grid_bound (A : Fin a → Mat ℚ d) (B : List (Mat ℚ d))
    (cover : Covers A m {x | x ∈ B}) (hm : Fintype.card ι * n ≤ m)
    (p : Slot d) (q : ι → Slot d)
    (rich : ∀ u : ι → Fin (n+1), ∃ X ∈ Subsemigroup.closure (Set.range A),
      coord X p = 1 ∧ ∀ i, coord X (q i) = ((u i).val : ℚ)) :
    (n+1)^Fintype.card ι ≤ B.length := by
  classical
  choose X hx hp hq using rich
  have li := independent hm p q X hp hq
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_fun, Fintype.card_fin] at li
  let W := Set.range (fun i => sample m (B.get i))
  have sub : Submodule.span ℚ (Set.range (fun u => sample m (X u))) ≤
      Submodule.span ℚ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, rfl⟩
    refine Submodule.span_mono ?_ (cover _ (hx u))
    rintro _ ⟨Y, hy, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    exact ⟨i, rfl⟩
  let _ := FiniteDimensional.span_of_finite ℚ (Set.finite_range (fun i => sample m (B.get i)))
  apply (li.trans (Submodule.finrank_mono sub)).trans
  apply (finrank_span_le_card (R := ℚ) W).trans
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans_eq (Fintype.card_fin _)

#print axioms product_mem
#print axioms padding_mem
#print axioms separator_mem
#print axioms independent
#print axioms grid_bound

end FastLaw.Box
