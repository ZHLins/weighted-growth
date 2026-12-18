import RunPolynomialTail

namespace LawBound
open Polynomial Constants

/-- Count the zero root separately and increase the weights at the two
    rational roots of unity. The set S already counts each sign once. -/
theorem signed_multiplicity_bound {P : ℂ[X]} (hn : P ≠ 0)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ≠ 0) (hr : ∀ z ∈ S, P.IsRoot z)
    (hone : (1 : ℂ) ∈ S) (hneg : (-1 : ℂ) ∈ S) {k : ℕ} (hk : 0 < k)
    (hz : X ^ k ∣ P)
    (hm : ∀ c : ℂ, c = 1 ∨ c = -1 → (X - C c) ^ k ∣ P) :
    S.card + k + 2 * (k - 1) ≤ P.natDegree := by
  classical
  have zero : k ≤ rootMultiplicity 0 P := by
    apply (le_rootMultiplicity_iff hn).mpr
    simpa using hz
  have signs (c : ℂ) (hc : c = 1 ∨ c = -1) : k ≤ rootMultiplicity c P :=
    (le_rootMultiplicity_iff hn).mpr (hm c hc)
  have sub : insert 0 S ⊆ P.roots.toFinset := by
    intro c hc
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact (rootMultiplicity_pos hn).mp (hk.trans_le zero)
    · exact hr c hc
  have nzero : (0 : ℂ) ∉ S := fun h => hS _ h rfl
  have total : rootMultiplicity 0 P + ∑ z ∈ S, rootMultiplicity z P ≤ P.natDegree := by
    rw [← Finset.sum_insert nzero (f := fun z => rootMultiplicity z P)]
    refine (Finset.sum_le_sum_of_subset sub).trans ?_
    simpa only [← count_roots, Multiset.toFinset_sum_count_eq] using card_roots' P
  have sum : S.card + (k - 1) + (k - 1) ≤ ∑ z ∈ S, rootMultiplicity z P := by
    let f (z : ℂ) : ℕ :=
      1 + (if z = 1 then k - 1 else 0) + (if z = -1 then k - 1 else 0)
    have val : ∑ z ∈ S, f z = S.card + (k - 1) + (k - 1) := by
      simp only [f,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
      rw [Finset.sum_ite_eq' S 1 (fun _ => k - 1),
        Finset.sum_ite_eq' S (-1) (fun _ => k - 1),ite_eq_left hone,ite_eq_left hneg]
    rw [← val]
    apply Finset.sum_le_sum
    intro z hz'
    by_cases a : z = 1
    · have b : z ≠ -1 := by rw [a]; norm_num
      have h := signs z (Or.inl a)
      simp only [f,ite_eq_left a,ite_eq_right b]
      omega
    by_cases b : z = -1
    · have h := signs z (Or.inr b)
      simp only [f,ite_eq_right a,ite_eq_left b]
      omega
    · simp only [f,ite_eq_right a,ite_eq_right b,add_zero]
      exact (rootMultiplicity_pos hn).mpr (hr z hz')
  omega

/-- Count the roots after accounting for both ends of the word and the
    additional multiplicity at each sign. -/
theorem multiple_roots_bound {u v : List Bool} (h : u.count true = v.count true)
    (hne : u ≠ v) (S : Finset ℂ) (hS : ∀ z ∈ S, z ≠ 0)
    (he : ∀ z ∈ S, (runs u).eval z = (runs v).eval z) {k : ℕ} (hk : 0 < k)
    (hl : ∀ j < k, (runs u).coeff j = (runs v).coeff j)
    (hr : ∀ j < k, (runs u.reverse).coeff j = (runs v.reverse).coeff j)
    (hone : (1 : ℂ) ∈ S) (hneg : (-1 : ℂ) ∈ S)
    (hm : ∀ c : ℂ, c = 1 ∨ c = -1 → (X - C c) ^ k ∣ runs u - runs v) :
    S.card + 2 * k + 2 * (k - 1) ≤ u.count true := by
  let P := runs u - runs v
  have hn : P ≠ 0 := fun eq => hne (runs_injective h (sub_eq_zero.mp eq))
  have hd : P.natDegree ≤ u.count true :=
    (natDegree_sub_le _ _).trans (max_le (runs_degree u) ((runs_degree v).trans h.ge))
  have top : P.natDegree + k ≤ u.count true := by
    by_contra! fail
    let j := u.count true - P.natDegree
    have hu : P.natDegree + j = u.count true := by unfold j; omega
    have hv : P.natDegree + j = v.count true := hu.trans h
    apply (leadingCoeff_ne_zero.mpr hn)
    rw [← coeff_natDegree]
    change (runs u - runs v).coeff P.natDegree = 0
    rw [coeff_sub,runs_reverse _ _ _ hu,runs_reverse _ _ _ hv,hr _ (by omega),sub_self]
  have dv : X ^ k ∣ P := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    change (runs u - runs v).coeff j = 0
    rw [coeff_sub,hl _ hj,sub_self]
  have roots (z : ℂ) (hz : z ∈ S) : P.IsRoot z := by
    change (runs u - runs v).eval z = 0
    rw [eval_sub,he z hz,sub_self]
  have lower := signed_multiplicity_bound hn S hS roots hone hneg hk dv hm
  omega

theorem length_bound_multiple {d : ℕ} (hd : 2 ≤ d) {u v : List Bool} (law : Common ℚ d u v)
    (hne : u ≠ v) (S : Finset ℂ) (hS : ∀ z ∈ S, z ≠ 0)
    (he : ∀ x y : List Bool, Common ℚ d x y → ∀ z ∈ S, (runs x).eval z = (runs y).eval z)
    (hi : ∀ x y : List Bool, Common ℚ d x y →
      ∀ j : ℕ, j < d - 1 → (runs x).coeff j = (runs y).coeff j)
    (hone : (1 : ℂ) ∈ S) (hneg : (-1 : ℂ) ∈ S)
    (hm : ∀ x y : List Bool, Common ℚ d x y →
      ∀ c : ℂ, c = 1 ∨ c = -1 → (X - C c) ^ (d - 1) ∣ runs x - runs y) :
    2 * S.card + 4 * (d - 1) + 4 * (d - 2) ≤ u.length ∧ u.length = v.length := by
  have pos : 0 < d := by omega
  have step {x y : List Bool} (hx : Common ℚ d x y) (ne : x ≠ y) :
      S.card + 2 * (d - 1) + 2 * (d - 2) ≤ x.count true := by
    have bound := multiple_roots_bound (counts_equal pos hx) ne S hS (he _ _ hx)
      (k := d-1) (by omega) (hi _ _ hx) (hi _ _ (common_reverse pos hx)) hone hneg (hm _ _ hx)
    omega
  have a := step law hne
  have b := step (common_flip law) (flipped_ne hne)
  have hu := flipped_count u
  have hv := flipped_count v
  have h := counts_equal pos law
  have k := counts_equal pos (common_flip law)
  omega

#check length_bound_multiple
#print axioms signed_multiplicity_bound
#print axioms multiple_roots_bound
#print axioms length_bound_multiple
end LawBound
