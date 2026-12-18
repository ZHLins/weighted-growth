import BudgetPower
import QuadSyntax
import Mathlib.Data.Nat.Choose.Bounds

namespace FastLaw

def L (d : ℕ) : ℕ := 4^d * B d * 2^d

def N (d : ℕ) : ℕ := WG.Fixed.bound d (L d)

theorem L_upper (d : ℕ) : L d ≤ 2^(7*d) := by
  refine (Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_left (4^d) (B_upper d))).trans ?_
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A strengthened elementary common multiple estimate. The offset of
two in the exponent works also for N=0,1 by truncated subtraction. -/
theorem small_tight (n : ℕ) :
    ∃ P : ℕ, 0 < P ∧ P ≤ 2^(2*n-2) ∧ ∀ i : ℕ, 0 < i → i ≤ n → i ∣ P := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n ≤ 1
    · refine ⟨1,by decide,Nat.succ_le_of_lt (pow_pos (by decide : 0 < 2) _),fun i hi le => ?_⟩
      rw [show i = 1 by omega]
    let h := (n+1)/2
    let m := n/2
    have split : h+m = n := by unfold h m;omega
    have mh : m ≤ h := by unfold h m;omega
    have lt : h < n := by unfold h;omega
    obtain ⟨P,hP,size,cover⟩ := ih h lt
    refine ⟨P * Nat.choose (h+m) m,Nat.mul_pos hP (Nat.choose_pos (Nat.le_add_left _ _)),?_,?_⟩
    · have choose : Nat.choose (h+m) m ≤ 2^(n-1) := by
        have b := ShortLaw.choose_half_bound (n-1) m
        rwa [show n-1+1 = h+m by omega] at b
      apply (Nat.mul_le_mul size choose).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold h;omega)
    · intro i hi le
      exact ShortLaw.extend_dvd mh cover hi (by omega)

/-- Odd prime powers do not exceed 3/2 times their totient. For powers
of two the previous power is the totient, so one extra factor two suffices. -/
theorem cover_B {d P : ℕ} (cover : ∀ i : ℕ, 0 < i → i ≤ 3*d/2 → i ∣ P) :
    B d ∣ 2*P := by
  apply least_B.mpr
  intro j pos ht
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p n hp hn =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Nat.totient_prime_pow_succ hp] at ht
      by_cases two : p = 2
      · subst p
        rw [pow_succ']
        simp only [show 2-1 = (1:ℕ) by decide,mul_one] at ht
        exact Nat.mul_dvd_mul_left _ (cover _ (by positivity) (by omega))
      · have ge := hp.two_le
        have a : 2 * p^(n+1) ≤ 3 * (p^n * (p-1)) := by
          rw [pow_succ,mul_left_comm 2,mul_left_comm 3]
          exact Nat.mul_le_mul_left _ (by omega)
        exact dvd_mul_of_dvd_right (cover _ pos (by omega)) _
  | coprime a b ha hb h ia ib =>
    have sub : ∀ k, k ∣ a*b → k.totient ≤ d :=
      fun k hk => (Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd hk)).trans ht
    exact h.mul_dvd_of_dvd_of_dvd
      (ia (by omega) (sub a (dvd_mul_right _ _)))
      (ib (by omega) (sub b (dvd_mul_left _ _)))

theorem B_tight (d : ℕ) (hd : 0 < d) : B d ≤ 2^(3*d-1) := by
  obtain ⟨P,hP,sz,cov⟩ := small_tight (3*d/2)
  apply (Nat.le_of_dvd (by positivity) (cover_B (d:=d) cov)).trans
  apply (Nat.mul_le_mul_left 2 sz).trans
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem L_tight (d : ℕ) (hd : 0 < d) : L d ≤ 2^(6*d-1) := by
  refine (Nat.mul_le_mul_right (2^d) (Nat.mul_le_mul_left (4^d) (B_tight d hd))).trans ?_
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem N_tight (d : ℕ) (hd : 0 < d) : N d ≤ 2^(6*d^3) := by
  have a := L_tight d hd
  have b : L d + 1 ≤ 2^(6*d) := by
    have lt : (2:ℕ)^(6*d-1) < 2^(6*d) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  unfold N WG.Fixed.bound
  rw [Nat.add_comm,Nat.choose_symm_add]
  apply (Nat.choose_add_le_add_one_pow _ _).trans
  apply (Nat.pow_le_pow_left b _).trans
  rw [← pow_mul,show 6*d*(d*d) = 6*d^3 by ring]

theorem N_sq_tight (d : ℕ) (hd : 0 < d) : N d ^ 2 ≤ 2^(12*d^3) := by
  refine (Nat.pow_le_pow_left (N_tight d hd) 2).trans ?_
  rw [← pow_mul,show 6*d^3*2 = 12*d^3 by ring]

theorem N_cube_tight (d : ℕ) (hd : 0 < d) : N d ^ 3 ≤ 2^(18*d^3) := by
  refine (Nat.pow_le_pow_left (N_tight d hd) 3).trans ?_
  rw [← pow_mul,show 6*d^3*3 = 18*d^3 by ring]

theorem N_upper (d : ℕ) (hd : 0 < d) : N d ≤ 2^(8*d^3) :=
  (N_tight d hd).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem N_sq_upper (d : ℕ) (hd : 0 < d) : N d ^ 2 ≤ 2^(16*d^3) :=
  (N_sq_tight d hd).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem N_cube_upper (d : ℕ) (hd : 0 < d) : N d ^ 3 ≤ 2^(24*d^3) :=
  (N_cube_tight d hd).trans (Nat.pow_le_pow_right (by decide) (by omega))

#check L_tight
#check N_tight
#print axioms L_upper
#print axioms small_tight
#print axioms cover_B
#print axioms B_tight
#print axioms L_tight
#print axioms N_tight
#print axioms N_sq_tight
#print axioms N_cube_tight
#print axioms N_upper
#print axioms N_sq_upper
#print axioms N_cube_upper
end FastLaw
