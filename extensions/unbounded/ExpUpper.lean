import ShortPower
import Mathlib.Data.Nat.Choose.Factorization

/- A binomial bound on small common multiples, without estimates on
   the distribution of primes. -/
namespace ShortLaw

theorem choose_half_bound (n k : ℕ) : Nat.choose (n+1) k ≤ 2^n := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | _ | k
    · simp
    · simp
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.choose_zero_right]
      exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _)
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ,mul_two]
      exact Nat.add_le_add (ih _) (ih _)

/-- A prime power above both summands causes a carry in their sum. -/
theorem carry_dvd {p k h m : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hh : h < p^k) (hm : m < p^k) (le : p^k ≤ h+m) :
    p ∣ Nat.choose (h+m) m := by
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero (Nat.le_add_left m h))).mpr
  let b := Nat.log p (h+m) + k + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (h+m) < b by unfold b;omega)]
  apply Finset.card_pos.mpr
  refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk,by unfold b;omega⟩,?_⟩⟩
  rw [Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hh,Nat.add_comm]
  exact le

/-- Extend a common multiple from h to h+m, where m ≤ h. -/
theorem extend_dvd {h m P : ℕ} (mh : m ≤ h)
    (cover : ∀ i : ℕ, 0 < i → i ≤ h → i ∣ P) {j : ℕ} (pos : 0 < j) (le : j ≤ h+m) :
    j ∣ P * Nat.choose (h+m) m := by
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p k hp hk =>
    by_cases small : p^k ≤ h
    · exact dvd_mul_of_dvd_left (cover _ pos small) _
    have dvd := carry_dvd hp hk (by omega : h < p^k) (by omega : m < p^k) le
    cases k with
    | zero => contradiction
    | succ k =>
      have lower : p^k ≤ h := by
        have step : p^k * 2 ≤ h+m := (Nat.mul_le_mul_left _ hp.two_le).trans
          (by rw [← pow_succ];exact le)
        omega
      rw [pow_succ]
      exact mul_dvd_mul (cover _ (pow_pos hp.pos _) lower) dvd
  | coprime a b ha hb co ia ib =>
    exact co.mul_dvd_of_dvd_of_dvd
      (ia (by omega) ((Nat.le_mul_of_pos_right a (by omega : 0 < b)).trans le))
      (ib (by omega) ((Nat.le_mul_of_pos_left b (by omega : 0 < a)).trans le))

/-- All positive integers up to N divide a common positive integer ≤ 4^N. -/
theorem small_multiple (N : ℕ) :
    ∃ P : ℕ, 0 < P ∧ P ≤ 2^(2*N) ∧ ∀ i : ℕ, 0 < i → i ≤ N → i ∣ P := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases small : N ≤ 1
    · refine ⟨1,by decide,Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _),fun i hi le => ?_⟩
      rw [show i = 1 by omega]
    let h := (N+1)/2
    let m := N/2
    have split : h+m = N := by unfold h m;omega
    have mh : m ≤ h := by unfold h m;omega
    have lt : h < N := by unfold h;omega
    obtain ⟨P,hP,size,cover⟩ := ih h lt
    refine ⟨P * Nat.choose (h+m) m,Nat.mul_pos hP (Nat.choose_pos (Nat.le_add_left _ _)),?_,?_⟩
    · have choose : Nat.choose (h+m) m ≤ 2^(N-1) := by
        have b := choose_half_bound (N-1) m
        rwa [show N-1+1 = h+m by omega] at b
      apply (Nat.mul_le_mul size choose).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold h;omega)
    · intro i hi le
      exact extend_dvd mh cover hi (by omega)

theorem Qupper_sharp (d : ℕ) : Q d ≤ 2^(4*(d*(d-1))) := by
  obtain ⟨P,hP,size,cover⟩ := small_multiple (2*(d*(d-1)))
  have dvd : Q d ∣ P := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    exact cover i lo up
  rw [← mul_assoc] at size
  exact (Nat.le_of_dvd hP dvd).trans size

theorem Qupper (d : ℕ) : Q d ≤ 2^(4*(2*(d*(d-1)))) :=
  (Qupper_sharp d).trans (Nat.pow_le_pow_right (by decide) (by omega))

#check Qupper_sharp
#check Qupper
#print axioms choose_half_bound
#print axioms carry_dvd
#print axioms extend_dvd
#print axioms small_multiple
#print axioms Qupper_sharp
#print axioms Qupper
end ShortLaw
