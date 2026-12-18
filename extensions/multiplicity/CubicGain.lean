import DepthCompare

namespace LawBound
open Finset

/-- Sum the divisor identity for the totient and bound the number of
    multiples of t by sending each multiple to its quotient by t. -/
theorem totient_columns (n : ℕ) :
    (∑ i ∈ range (n+1), i) ≤ ∑ t ∈ Icc 1 n, n / t * t.totient := by
  have row (i : ℕ) (hi : i ∈ range (n+1)) :
      i = ∑ t ∈ Icc 1 n, if t ∈ i.divisors then t.totient else 0 := by
    have eq : (Icc 1 n).filter (fun t => t ∈ i.divisors) = i.divisors := by
      ext t
      rw [mem_filter]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      obtain ⟨dv,ne⟩ := Nat.mem_divisors.mp h
      exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,
        (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv).trans (Nat.le_of_lt_succ (mem_range.mp hi))⟩
    rw [← sum_filter,eq,Nat.sum_totient]
  rw [sum_congr rfl row,sum_comm]
  apply sum_le_sum
  intro t ht
  rw [← sum_filter,sum_const_nat (fun _ _ => rfl)]
  apply Nat.mul_le_mul_right
  have count : ((range (n+1)).filter (fun i => t ∈ i.divisors)).card ≤ (Icc 1 (n/t)).card := by
    apply card_le_card_of_injOn (fun i => i/t)
    · intro i hi
      obtain ⟨lo,dv⟩ := mem_filter.mp hi
      obtain ⟨dv',ne⟩ := Nat.mem_divisors.mp dv
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv')
        (mem_Icc.mp ht).1,Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp lo))⟩
    · intro i hi j hj eq
      have a := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp hi).2).1
      have b := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_filter.mp hj).2).1
      exact a.symm.trans ((congrArg (· * t) eq).trans b)
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using count

/-- The first floor(n/3) columns cost at most n each. All other
    multiplicities are at most two. -/
theorem totient_quadratic (n : ℕ) :
    n^2 ≤ 12 * ∑ t ∈ Icc 1 n, t.totient := by
  have upper : (∑ i ∈ range (n+1), i) ≤
      ∑ t ∈ Icc 1 n, ((if t ≤ n / 3 then n else 0) + 2*t.totient) := by
    refine (totient_columns n).trans ?_
    apply sum_le_sum
    intro t ht
    by_cases h : t ≤ n / 3
    · rw [ite_eq_left h]
      exact le_trans ((Nat.mul_le_mul_left _ (Nat.totient_le t)).trans
        (Nat.div_mul_le_self n t)) (Nat.le_add_right _ _)
    · rw [ite_eq_right h,zero_add]
      have lt : n / t < 3 := (Nat.div_lt_iff_lt_mul (mem_Icc.mp ht).1).mpr (by omega)
      exact Nat.mul_le_mul_right _ (by omega)
  have trunc : (Icc 1 n).filter (fun t => t ≤ n / 3) = Icc 1 (n / 3) := by
    ext t
    simp only [mem_filter,mem_Icc]
    omega
  rw [sum_add_distrib,← sum_filter,trunc,sum_const_nat (fun _ _ => rfl),Nat.card_Icc,
    Nat.add_sub_cancel,← mul_sum] at upper
  have tri := sum_range_id_mul_two (n+1)
  rw [Nat.add_sub_cancel] at tri
  have head := Nat.mul_le_mul_right n (Nat.mul_div_le n 3)
  nlinarith

/-- A cubic increment over the unweighted count, without any prime estimates. -/
theorem cubic_gain {n d : ℕ} (h : 2*n+1 ≤ d) :
    12 * (∑ t ∈ orders d, t.totient) + n^3 ≤
    12 * (∑ t ∈ orders d, t.totient * depth d t) := by
  have gain := depth_extra d (Icc 1 n) (fun _ ht => (mem_Icc.mp ht).1)
  have lower : (∑ t ∈ Icc 1 n, t.totient) * n ≤
      ∑ t ∈ Icc 1 n, t.totient * (d - t.totient - 1) := by
    rw [sum_mul]
    apply sum_le_sum
    intro t ht
    have le := (Nat.totient_le t).trans (mem_Icc.mp ht).2
    exact Nat.mul_le_mul_left _ (by omega)
  have quad := Nat.mul_le_mul_right n (totient_quadratic n)
  nlinarith

#check cubic_gain
#print axioms totient_columns
#print axioms totient_quadratic
#print axioms cubic_gain
end LawBound
