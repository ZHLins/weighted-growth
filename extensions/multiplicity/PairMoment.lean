import BoxPairs

namespace LawBound
open Finset

/-- Group the totient weights by distinct products, accounting for every
ordered coprime representation. The whole square fits when 2*n ≤ d. -/
theorem pair_fibers {n d : ℕ} (hd : 2*n ≤ d) :
    (∑ a ∈ boxPairs n, a.1.totient * a.2.totient) =
      ∑ t ∈ orders d, repCount n t * t.totient := by
  have mem : ∀ a ∈ boxPairs n, (fun p : ℕ × ℕ => p.1 * p.2) a ∈ orders d := by
    intro a ha
    obtain ⟨h,hc⟩ := mem_filter.mp ha
    obtain ⟨hm,hk⟩ := mem_product.mp h
    obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    refine mem_orders.mpr ⟨a.1,a.2,hm,hk,hc,rfl,?_⟩
    have l := Nat.totient_le a.1
    have r := Nat.totient_le a.2
    omega
  calc
    _ = ∑ a ∈ boxPairs n, (a.1 * a.2).totient := by
      exact sum_congr rfl fun _ ha => (Nat.totient_mul (mem_filter.mp ha).2).symm
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to' mem Nat.totient]
      simp only [sum_const, smul_eq_mul, repCount]

/-- Products above the square have no representations. -/
theorem repCount_zero {n t : ℕ} (ht : n^2 < t) : repCount n t = 0 := by
  rw [repCount, card_eq_zero, eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨hbox,heq⟩ := mem_filter.mp ha
  obtain ⟨hm,hk⟩ := mem_product.mp (mem_filter.mp hbox).1
  subst t
  rw [sq] at ht
  exact ht.not_ge (Nat.mul_le_mul (mem_Icc.mp hm).2 (mem_Icc.mp hk).2)

/-- Weighted Cauchy--Schwarz separates the sum over distinct orders
from the second moment of the representation counts. -/
theorem pair_moment {n d : ℕ} (hd : 2*n ≤ d) :
    (∑ a ∈ boxPairs n, a.1.totient * a.2.totient)^2 ≤
      (∑ t ∈ orders d, t.totient) * (n^2 * (∑ t ∈ orders d, (repCount n t)^2)) := by
  rw [pair_fibers hd, mul_sum]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _)
  intro t _
  by_cases ht : t ≤ n^2
  · calc
      _ = t.totient * (t.totient * (repCount n t)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.totient_le t).trans ht))
  · simp [repCount_zero (lt_of_not_ge ht)]

#check pair_moment
#print axioms pair_fibers
#print axioms repCount_zero
#print axioms pair_moment

end LawBound
