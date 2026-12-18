import PrimeOrbit
import OrbitAuto
import RatioLower
import BudgetPower

namespace FastLaw
open Polynomial
variable {d : ℕ}

/-- Divisibility of a finite order reduces to the prime powers dividing it. -/
theorem orders_via {j N : ℕ} (hj : 0 < j) (h : ∀ p k : ℕ, Nat.Prime p →
    p^(k+1) ∣ j → p^(k+1) ∣ N) : j ∣ N := by
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p k hp hk =>
    cases k with
    | zero => simp
    | succ k => exact h p k hp (dvd_refl _)
  | coprime a b ha hb co ia ib =>
    exact co.mul_dvd_of_dvd_of_dvd
      (ia (by omega) (fun p k hp dv => h p k hp (dvd_mul_of_dvd_left dv _)))
      (ib (by omega) (fun p k hp dv => h p k hp (dvd_mul_of_dvd_right dv _)))

theorem period_via (d : ℕ)
    (p2 : ∀ (A : Matrix (Fin d) (Fin d) ℚ) (x y : AlgebraicClosure ℚ),
      aeval x A.charpoly = 0 → aeval y A.charpoly = 0 →
      ∀ k n : ℕ, IsPrimitiveRoot ((x/y)^n) (2^(k+1)) → (2^(k+1)).totient ≤ d) :
    RationalPeriod d (B d) := by
  intro A x y hx hy m hm eq
  by_cases zy : y = 0
  · rw [zy,zero_pow hm.ne'] at eq
    rw [zy,eq_zero_of_pow_eq_zero eq]
  have fin : IsOfFinOrder (x/y) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm, by rw [div_pow,eq,div_self (pow_ne_zero _ zy)]⟩
  have all : orderOf (x/y) ∣ B d := by
    apply orders_via fin.orderOf_pos
    intro p k hp dv
    obtain ⟨n,hn⟩ := dv
    have hq : IsPrimitiveRoot ((x/y)^n) (p^(k+1)) :=
      (IsPrimitiveRoot.orderOf (x/y)).pow fin.orderOf_pos (hn.trans (Nat.mul_comm _ _))
    apply B_dvd (pow_pos hp.pos _)
    by_cases two : p = 2
    · subst p
      exact p2 A x y hx hy k n hq
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨σ,hσ⟩ := oddOrbit p k two hq
    exact primeOrbit_bound A hx hy hq σ hσ
  have pow := orderOf_dvd_iff_pow_eq_one.mp all
  rwa [div_pow,div_eq_one_iff_eq (pow_ne_zero _ zy)] at pow

theorem period_iff (hd : 2 ≤ d)
    (p2 : ∀ (A : Matrix (Fin d) (Fin d) ℚ) (x y : AlgebraicClosure ℚ),
      aeval x A.charpoly = 0 → aeval y A.charpoly = 0 →
      ∀ k n : ℕ, IsPrimitiveRoot ((x/y)^n) (2^(k+1)) → (2^(k+1)).totient ≤ d)
    (N : ℕ) : RationalPeriod d N ↔ B d ∣ N := by
  constructor
  · exact fun h => least_B.mpr (necessary hd h)
  rintro ⟨j,rfl⟩ A x y hx hy m hm eq
  rw [pow_mul,pow_mul,period_via d p2 A x y hx hy m hm eq]

theorem period_tiny (hd : d ≤ 1) (N : ℕ) : RationalPeriod d N := by
  intro A x y hx hy m hm eq
  have h := ShortLaw.separate A hx hy hm eq
  have q : ShortLaw.Q d = 1 := by
    have t : d-1 = 0 := by omega
    simp [ShortLaw.Q,t]
  rw [q,pow_one,pow_one] at h
  rw [h]

theorem rationalPeriod_one (N : ℕ) : RationalPeriod 1 N := period_tiny le_rfl N

#check period_iff
#check period_via
#print axioms orders_via
#print axioms period_via
#print axioms period_iff
#print axioms period_tiny
#print axioms rationalPeriod_one
end FastLaw
