import Budget

namespace LawBound

/-- In the dimension budget, putting all extra copies on the less costly
    side achieves at least the depth r+s-1. This is a statement about
    dimensions, not an assumption on the form of arbitrary tests. -/
theorem budget_two_sides {d r s : ℕ} {a b : ℂ} (hr : 0 < r) (hs : 0 < s)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (hd : r * (minpoly ℚ a).natDegree + s * (minpoly ℚ b).natDegree ≤ d) :
    r + s - 1 ≤ depth d (orderOf (a*b)) := by
  apply (budget_iff (by omega : 0 < r + s - 1)).mpr
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Nat.succ_mul,Nat.succ_mul] at hd
  rw [show i.succ + j.succ - 1 = (i+j).succ by omega]
  rcases le_total (minpoly ℚ a).natDegree (minpoly ℚ b).natDegree with le | le
  · refine ⟨a,b,ha,hb,?_,rfl⟩
    have h := Nat.mul_le_mul_left j le
    rw [Nat.succ_mul,add_mul]
    omega
  · refine ⟨b,a,hb,ha,?_,mul_comm a b⟩
    have h := Nat.mul_le_mul_left i le
    rw [Nat.succ_mul,add_mul]
    omega

#check budget_two_sides
#print axioms budget_two_sides

/-- Orders obtained by taking the first factor to be one give explicit
    improvements over the count with each primitive root used once.
    The selected set need not be contained in the admissible orders. -/
theorem depth_extra (d : ℕ) (S : Finset ℕ) (pos : ∀ t ∈ S, 0 < t) :
    (∑ t ∈ orders d, t.totient) + (∑ t ∈ S, t.totient * (d - t.totient - 1)) ≤
    ∑ t ∈ orders d, t.totient * depth d t := by
  let R := S.filter (fun t => 1 + t.totient ≤ d)
  have incl : R ⊆ orders d := by
    intro t ht
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ht
    refine mem_orders.mpr ⟨1,t,by decide,pos _ mem,Nat.coprime_one_left _,one_mul _,?_⟩
    simpa using h
  have trunc : (∑ t ∈ R, t.totient * (d - t.totient - 1)) =
      ∑ t ∈ S, t.totient * (d - t.totient - 1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro t ht hn
    have le : ¬1 + t.totient ≤ d := fun e => hn (Finset.mem_filter.mpr ⟨ht,e⟩)
    rw [show d - t.totient - 1 = 0 by omega,mul_zero]
  have gain : (∑ t ∈ R, t.totient * (d - t.totient - 1)) ≤
      ∑ t ∈ orders d, t.totient * (depth d t - 1) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset incl)
    apply Finset.sum_le_sum
    intro t ht
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp ht
    have dep : d - t.totient ≤ depth d t := by
      apply depth_ge
      refine ⟨1,t,by decide,pos _ mem,Nat.coprime_one_left _,one_mul _,?_⟩
      rw [Nat.totient_one,mul_one]
      omega
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right dep _)
  rw [trunc] at gain
  refine (Nat.add_le_add_left gain _).trans ?_
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t ht
  have dep := (depth_spec ht).1
  have e : 1 + (depth d t - 1) = depth d t := by omega
  calc
    _ = t.totient * (1 + (depth d t - 1)) := by rw [mul_add,mul_one]
    _ ≤ _ := by rw [e]

/-- Orders 1 and 2 have totient one. Orders 3, 4 and 6 have totient two. -/
theorem depth_compare (d : ℕ) :
    (∑ t ∈ orders d, t.totient) + 2 * (d-2) + 6 * (d-3) ≤
      ∑ t ∈ orders d, t.totient * depth d t := by
  have h := depth_extra d {1,2,3,4,6} (by decide +kernel)
  have e1 : Nat.totient 1 = 1 := by decide +kernel
  have e2 : Nat.totient 2 = 1 := by decide +kernel
  have e3 : Nat.totient 3 = 2 := by decide +kernel
  have e4 : Nat.totient 4 = 2 := by decide +kernel
  have e6 : Nat.totient 6 = 2 := by decide +kernel
  simp [e1,e2,e3,e4,e6] at h
  omega

theorem depth_strict {d : ℕ} (hd : 4 ≤ d) :
    (∑ t ∈ orders d, t.totient) + 2 * (d-2) <
      ∑ t ∈ orders d, t.totient * depth d t := by
  have h := depth_compare d
  omega

#check depth_extra
#check depth_compare
#check depth_strict
#print axioms depth_extra
#print axioms depth_compare
#print axioms depth_strict

end LawBound
