import FullLength

namespace LawBound
open Constants Polynomial

/-- A finite set can contain nonroots. Such points contribute zero. -/
theorem sum_multiplicities_le {P : ℂ[X]} (hn : P ≠ 0) (S : Finset ℂ) :
    (∑ z ∈ S, rootMultiplicity z P) ≤ P.natDegree := by
  classical
  let R := P.roots.toFinset
  have eq : (∑ z ∈ R, rootMultiplicity z P) = ∑ z ∈ S ∪ R, rootMultiplicity z P := by
    apply Finset.sum_subset Finset.subset_union_right
    intro z _ hz
    apply rootMultiplicity_eq_zero
    exact fun h => hz (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr h))
  refine (Finset.sum_le_sum_of_subset (Finset.subset_union_left (s₂ := R))).trans ?_
  rw [← eq]
  simpa only [R, ← count_roots, Multiset.toFinset_sum_count_eq] using card_roots' P

/-- Each primitive root of order t gives its own multiplicity. The root
    zero is disjoint from every group of primitive roots considered here. -/
theorem order_multiplicities {P : ℂ[X]} (hn : P ≠ 0) (T : Finset ℕ)
    (weight : ℕ → ℕ) (ht : ∀ t ∈ T, 0 < t)
    (hm : ∀ t ∈ T, ∀ z : ℂ, IsPrimitiveRoot z t → (X - C z) ^ weight t ∣ P)
    {k : ℕ} (hk : X ^ k ∣ P) :
    (∑ t ∈ T, t.totient * weight t) + k ≤ P.natDegree := by
  classical
  let S := T.biUnion (fun t => primitiveRoots t ℂ)
  have nzero : (0 : ℂ) ∉ S := by
    intro hz
    obtain ⟨t,mem,h⟩ := Finset.mem_biUnion.mp hz
    exact (isPrimitiveRoot_of_mem_primitiveRoots h).ne_zero (ht t mem).ne' rfl
  have total := sum_multiplicities_le hn (insert 0 S)
  rw [Finset.sum_insert nzero,add_comm] at total
  refine le_trans (Nat.add_le_add ?_ ?_) total
  · unfold S
    rw [Finset.sum_biUnion (by
      intro i _ j _ hij
      exact IsPrimitiveRoot.disjoint hij)]
    apply Finset.sum_le_sum
    intro t mem
    rw [← Complex.card_primitiveRoots]
    apply le_trans (le_of_eq (Finset.sum_const_nat
      (f := fun _ : ℂ => weight t) (fun _ _ => rfl)).symm)
    apply Finset.sum_le_sum
    intro z hz
    exact (le_rootMultiplicity_iff hn).mpr (hm _ mem _ (isPrimitiveRoot_of_mem_primitiveRoots hz))
  · apply (le_rootMultiplicity_iff hn).mpr
    simpa using hk

theorem count_by_order {d : ℕ} (hd : 2 ≤ d) {u v : List Bool} (law : Common ℚ d u v)
    (hne : u ≠ v) (T : Finset ℕ) (weight : ℕ → ℕ) (ht : ∀ t ∈ T, 0 < t)
    (hm : ∀ t ∈ T, ∀ z : ℂ, IsPrimitiveRoot z t →
      (X - C z) ^ weight t ∣ runs u - runs v) :
    (∑ t ∈ T, t.totient * weight t) + 2 * (d-1) ≤ u.count true := by
  have h := counts_equal (by omega) law
  let P := runs u - runs v
  have hn : P ≠ 0 := fun eq => hne (runs_injective h (sub_eq_zero.mp eq))
  have deg : P.natDegree ≤ u.count true :=
    (natDegree_sub_le _ _).trans (max_le (runs_degree u) ((runs_degree v).trans h.ge))
  have top : P.natDegree + (d-1) ≤ u.count true := by
    by_contra! fail
    let j := u.count true - P.natDegree
    have hu : P.natDegree + j = u.count true := by unfold j; omega
    have hv : P.natDegree + j = v.count true := hu.trans h
    have hr := initial_equal hd (common_reverse (by omega) law) j (by omega)
    apply (leadingCoeff_ne_zero.mpr hn)
    rw [← coeff_natDegree]
    change (runs u - runs v).coeff P.natDegree = 0
    rw [coeff_sub,runs_reverse _ _ _ hu,runs_reverse _ _ _ hv,hr,sub_self]
  have dv : X ^ (d-1) ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    change (runs u - runs v).coeff j = 0
    rw [coeff_sub,initial_equal hd law j hj,sub_self]
  have lower := order_multiplicities hn T weight ht hm dv
  omega

theorem length_by_order {d : ℕ} (hd : 2 ≤ d) {u v : List Bool} (law : Common ℚ d u v)
    (hne : u ≠ v) (T : Finset ℕ) (weight : ℕ → ℕ) (ht : ∀ t ∈ T, 0 < t)
    (hm : ∀ x y : List Bool, Common ℚ d x y → ∀ t ∈ T, ∀ z : ℂ, IsPrimitiveRoot z t →
      (X - C z) ^ weight t ∣ runs x - runs y) :
    2 * (∑ t ∈ T, t.totient * weight t) + 4 * (d-1) ≤ u.length ∧ u.length = v.length := by
  have a := count_by_order hd law hne T weight ht (hm _ _ law)
  have b := count_by_order hd (common_flip law) (flipped_ne hne) T weight ht
    (hm _ _ (common_flip law))
  have hu := flipped_count u
  have hv := flipped_count v
  have h := counts_equal (by omega) law
  have k := counts_equal (by omega) (common_flip law)
  omega

#check length_by_order
#print axioms sum_multiplicities_le
#print axioms order_multiplicities
#print axioms count_by_order
#print axioms length_by_order
end LawBound
