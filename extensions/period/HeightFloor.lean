import Prices
import BudgetLower

namespace FastLaw

theorem L_lower (d : ℕ) : 2^(4*d) ≤ L d := by
  apply le_trans _ (Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_left (4^d) (B_lower d)))
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem choose_lower (k m a : ℕ) (h : k * a ≤ m) :
    a^k ≤ (k + m).choose m := by
  rw [Nat.add_comm,Nat.choose_symm_add]
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ ≤ k^k * a^k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
    _ = (k*a)^k := (mul_pow ..).symm
    _ ≤ (m+k+1-k)^k := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_sub_le_descFactorial _ _

theorem N_lower (d : ℕ) : 2^(2*d^3) ≤ N d := by
  have h : d*d * 2^(2*d) ≤ L d := by
    have le : d ≤ 2^d := Nat.lt_two_pow_self.le
    apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)) (le_trans _ (L_lower d))
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 2*d^3 = 2*d*(d*d) by ring,pow_mul]
  exact choose_lower _ _ _ h

/-- This lower bound concerns the specified elimination budget, not the
minimal bit complexity of an algorithm deciding the property. -/
theorem amplitude_lower (d : ℕ) : 2^(2^(2*d^3)) ≤ WG.Bit.amplitude d (L d) := by
  change _ ≤ (WG.Bit.factor d (L d)+1) * (4*N d+3)^N d
  calc
    _ ≤ 2^N d := Nat.pow_le_pow_right (by decide) (N_lower d)
    _ ≤ (4*N d+3)^N d := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem price_lower (d : ℕ) : 2^(8*d^3) ≤ price d := by
  have q : N d ^ 2 * N d ≤ queryTariff d := by
    have a := Nat.mul_le_mul_left (N d ^ 2) (show N d ≤ 6*N d + 1 by omega)
    unfold queryTariff
    omega
  rw [show 8*d^3 = 2*d^3*4 by ring,pow_mul]
  apply (Nat.pow_le_pow_left (N_lower d) 4).trans
  rw [show N d ^ 4 = N d * (N d ^ 2 * N d) by ring]
  exact (Nat.mul_le_mul (Nat.le_succ _) q).trans (Nat.le_add_right _ _)

theorem pair_width_lower (d : ℕ) :
    2^(2*d^3) ≤ L d * N d * (d*d+1+d) + 1 := by
  have l : 0 < L d := lt_of_lt_of_le (by positivity) (L_lower d)
  exact (N_lower d).trans ((Nat.le_mul_of_pos_left _ l).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < d*d+1+d)).trans (Nat.le_succ _)))

theorem amplitude_strict (C d : ℕ) (hd : C ≤ d) (hp : 0 < d) :
    2^(C*d^3) < WG.Bit.amplitude d (L d) := by
  apply lt_of_lt_of_le _ (amplitude_lower d)
  apply Nat.pow_lt_pow_right (by decide)
  have le : d ≤ d^3 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 3 by decide)
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_of_le_of_lt (hd.trans le) Nat.lt_two_pow_self)
    Nat.lt_two_pow_self

theorem no_amplitude_single :
    ¬ ∃ C : ℕ, ∀ d : ℕ, 0 < d → WG.Bit.amplitude d (L d) ≤ 2^(C*d^3) := by
  rintro ⟨C,h⟩
  exact (amplitude_strict C (C+1) (Nat.le_succ _) (by omega)).not_ge (h _ (by omega))

#print axioms price_lower
#print axioms pair_width_lower
#print axioms amplitude_strict
#print axioms no_amplitude_single
#print axioms L_lower
#print axioms N_lower
#print axioms amplitude_lower
end FastLaw
