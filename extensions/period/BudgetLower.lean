import BudgetPower
import Mathlib.Data.Nat.Choose.Sum

namespace FastLaw

theorem small_dvd {j d : ℕ} (hj : 0 < j) (le : j ≤ d+1) : j ∣ B d := by
  by_cases one : j = 1
  · rw [one]
    exact one_dvd _
  exact B_dvd hj (Nat.le_of_lt_succ ((Nat.totient_lt j (by omega)).trans_le le))

/-- Each scaled binomial coefficient divides the simultaneous power.
For every prime the valuation fits below the logarithm of d+1. -/
theorem choose_dvd_B {k d : ℕ} (hk : k ≤ d) :
    (d+1) * d.choose k ∣ B d := by
  rw [Nat.add_one_mul_choose_eq,Nat.mul_comm,Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp dv
  have le := Nat.succ_le_succ hk
  have pos := Nat.choose_ne_zero le
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (Nat.succ_ne_zero _) pos),
    Nat.factorization_mul (Nat.succ_ne_zero _) pos,Finsupp.add_apply] at dv
  exact small_dvd (pow_pos hp.pos _) (Nat.pow_le_of_le_log (Nat.succ_ne_zero _)
    (dv.trans (Nat.factorization_add_factorization_choose_le_log le)))

theorem B_lower (d : ℕ) : 2^d ≤ B d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d)
  rw [← Nat.sum_range_choose,Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.range (d+1), B d := by
      apply Finset.sum_le_sum
      intro k hk
      exact Nat.le_of_dvd (Bpos d) (choose_dvd_B (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]

#check B_lower
#print axioms small_dvd
#print axioms choose_dvd_B
#print axioms B_lower
end FastLaw
