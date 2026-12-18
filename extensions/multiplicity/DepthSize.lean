import Budget

namespace LawBound
open Finset

/-- The contribution of any one order is bounded by the product of
    the two parts of a dimension budget. -/
theorem depth_cap (d : ℕ) :
    4 * (∑ t ∈ orders d, t.totient * depth d t) ≤ (orders d).card * d^2 := by
  classical
  rw [Finset.mul_sum,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨m,n,_,_,hc,h,hd⟩ := (depth_spec ht).2
  have am (x y : ℕ) : 4 * (x*y) ≤ (x+y)^2 := by
    rcases le_total x y with hy|hx
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hy
      nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
      nlinarith
  have aux := (am _ _).trans (Nat.pow_le_pow_left hd 2)
  rw [show t.totient = m.totient*n.totient by rw [← h,Nat.totient_mul hc]]
  convert aux using 1
  ring

/-- Every order available in half the dimension has at least one
    extra layer. -/
theorem extra_half {d h : ℕ} (le : 2*h ≤ d) :
    (∑ t ∈ orders d, t.totient) + (∑ t ∈ orders h, t.totient) ≤
      ∑ t ∈ orders d, t.totient * depth d t := by
  have sub : orders h ⊆ orders d := by
    intro t ht
    obtain ⟨m,n,hm,hn,hc,he,hi⟩ := mem_orders.mp ht
    exact mem_orders.mpr ⟨m,n,hm,hn,hc,he,by omega⟩
  have add : (∑ t ∈ orders h, t.totient) ≤
      ∑ t ∈ orders d, t.totient * (depth d t - 1) := by
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro t ht
    obtain ⟨m,n,hm,hn,hc,he,hi⟩ := mem_orders.mp ht
    have dep : 2 ≤ depth d t := depth_ge ⟨m,n,hm,hn,hc,he,by omega⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine (Nat.add_le_add_left add _).trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have pos := (depth_spec ht).1
  rw [Nat.mul_sub_left_distrib,mul_one]
  have := Nat.le_mul_of_pos_right t.totient pos
  omega

#check depth_cap
#check extra_half
#print axioms depth_cap
#print axioms extra_half
end LawBound
