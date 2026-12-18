import BoxPairs

namespace LawBound
open Finset

/-- Each class of positive denominators with the same binary logarithm
contributes at most n. This bound also holds for the empty interval. -/
theorem dyadic_sum (n : ℕ) :
    (∑ j ∈ Icc 1 n, n / j) ≤ n * (Nat.log 2 n + 1) := by
  have maps : ∀ j ∈ Icc 1 n, Nat.log 2 j ∈ range (Nat.log 2 n + 1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hj).2))
  rw [← sum_fiberwise_of_maps_to maps (fun j => n / j)]
  calc
    _ ≤ ∑ _ ∈ range (Nat.log 2 n + 1), n := by
      apply sum_le_sum
      intro k _
      let D := (Icc 1 n).filter (fun j => Nat.log 2 j = k)
      have sub : D ⊆ Ico (2^k) (2^(k+1)) := by
        intro j hj
        obtain ⟨h,e⟩ := mem_filter.mp hj
        rw [← e]
        exact mem_Ico.mpr ⟨Nat.pow_log_le_self _ (Nat.ne_of_gt (mem_Icc.mp h).1),
          Nat.lt_pow_succ_log_self (by decide) _⟩
      have cnt : D.card ≤ 2^k := by
        apply (card_le_card sub).trans
        rw [Nat.card_Ico, pow_succ]
        omega
      calc
        _ ≤ ∑ _ ∈ D, n / (2^k) := by
          exact sum_le_sum fun j hj =>
            Nat.div_le_div_left (mem_Ico.mp (sub hj)).1 (by positivity)
        _ = D.card * (n / (2^k)) := by rw [sum_const, smul_eq_mul]
        _ ≤ 2^k * (n / (2^k)) := Nat.mul_le_mul_right _ cnt
        _ ≤ n := Nat.mul_div_le _ _
    _ = _ := by rw [sum_const, smul_eq_mul, card_range, mul_comm]

#check dyadic_sum
#print axioms dyadic_sum

end LawBound
