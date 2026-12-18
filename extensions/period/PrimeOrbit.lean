import Periods

namespace FastLaw
open Polynomial
variable {E : Type} [Field E] [Algebra ℚ E] {p k l m d n : ℕ}

theorem fixed_multiple (σ : E ≃ₐ[ℚ] E) {a : E} (h : (σ^l) a = a) (dv : l ∣ m) :
    (σ^m) a = a := by
  obtain ⟨j,rfl⟩ := dv
  induction j with
  | zero => rw [mul_zero,pow_zero]; rfl
  | succ j ih => rw [Nat.mul_succ,pow_add,AlgEquiv.mul_apply,h,ih]

theorem prime_dvd_lcm (hp : p.Prime) (hl : 0 < l) (hm : 0 < m)
    (dv : p^k ∣ Nat.lcm l m) : p^k ∣ l ∨ p^k ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_pos hl hm).ne',
    Nat.factorization_lcm hl.ne' hm.ne', Finsupp.sup_apply] at dv
  rw [hp.pow_dvd_iff_le_factorization hl.ne', hp.pow_dvd_iff_le_factorization hm.ne']
  exact le_max_iff.mp dv

theorem common_period [Fact p.Prime] {a b : E} (σ : E ≃ₐ[ℚ] E)
    (ha : (σ^l) a = a) (hb : (σ^m) b = b) (hl : 0 < l) (hm : 0 < m)
    (period : ∀ j : ℕ, (σ^j) (a/b) = a/b → p^k ∣ j) : p^k ∣ l ∨ p^k ∣ m := by
  apply prime_dvd_lcm Fact.out hl hm
  apply period
  rw [map_div₀,fixed_multiple σ ha (Nat.dvd_lcm_left _ _),
    fixed_multiple σ hb (Nat.dvd_lcm_right _ _)]

/-- If an automorphism fixes a primitive p-th root, taking its p-th
power fixes the entire next layer of p-power roots. -/
theorem lift_fixed [Fact p.Prime] (σ : E ≃ₐ[ℚ] E) {t r : E}
    (hr : IsPrimitiveRoot r p) (fix : σ r = r) (ht : σ (t^p) = t^p) :
    (σ^p) t = t := by
  by_cases hn : t = 0
  · rw [hn, map_zero]
  let w := (σ t)/t
  have unit : w^p = 1 := by
    unfold w
    rw [div_pow,← map_pow,ht,div_self (pow_ne_zero _ hn)]
  have inv : σ w = w := by
    obtain ⟨j,_,hj⟩ := hr.eq_pow_of_pow_eq_one unit
    rw [← hj,map_pow,fix]
  have scale (j : ℕ) : (σ^j) t = w^j * t := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ j ih =>
      have wt : σ t = w * t := (div_mul_cancel₀ _ hn).symm
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,inv,wt,pow_succ,mul_assoc]
  rw [scale p,unit,one_mul]

theorem climb [Fact p.Prime] (σ : E ≃ₐ[ℚ] E) {z r : E} (hr : IsPrimitiveRoot r p)
    (fix : σ r = r) (ht : σ (z^(p^k)) = z^(p^k)) :
    (σ^(p^k)) z = z := by
  induction k generalizing σ with
  | zero => simpa using ht
  | succ k ih =>
    rw [pow_succ, pow_mul] at ht
    rw [pow_succ',pow_mul]
    exact ih (σ^p) (fixed_multiple σ (l:=1) (by rwa [pow_one]) (one_dvd p))
      (lift_fixed σ hr fix ht)

omit [Algebra ℚ E] in
theorem primitive_top [Fact p.Prime] {w : E} (unit : w^(p^(k+1)) = 1)
    (top : w^(p^k) ≠ 1) : IsPrimitiveRoot w (p^(k+1)) := by
  have hp : p.Prime := Fact.out
  have eq : orderOf w = p^(k+1) := by
    obtain ⟨e,he,eq⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one unit)
    by_cases h : e = k+1
    · exact eq.trans (by rw [h])
    exact (top (orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p (by omega : e ≤ k)))).elim
  rw [← eq]
  exact IsPrimitiveRoot.orderOf _

theorem prime_catch [Fact p.Prime] {z : E} (hz : IsPrimitiveRoot z (p^(k+1)))
    (σ : E ≃ₐ[ℚ] E) (period : ∀ j : ℕ, (σ^j) z = z → (p^(k+1)).totient ∣ j)
    (dv : p^k ∣ l) (inv : (σ^m) ((σ^l) z / z) = (σ^l) z / z) :
    (p^(k+1)).totient ∣ l ∨ (p^(k+1)).totient ∣ m := by
  have hp : p.Prime := Fact.out
  have nz := hz.ne_zero (pow_ne_zero _ hp.ne_zero)
  by_cases h : (σ^l) (z^(p^k)) = z^(p^k)
  · left
    have hr : IsPrimitiveRoot (z^(p^k)) p := hz.pow (pow_pos hp.pos _) (pow_succ _ _)
    have e := climb (σ^l) hr h h
    rw [← pow_mul] at e
    have full := period _ e
    rw [Nat.totient_prime_pow_succ hp] at full ⊢
    have cop : (p^k).Coprime (p-1) :=
      ((Nat.coprime_self_sub_right hp.pos).mpr (Nat.coprime_one_right _)).pow_left _
    exact cop.mul_dvd_of_dvd_of_dvd dv
      (cop.symm.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_left _ _) full))
  right
  have prim : IsPrimitiveRoot ((σ^l) z / z) (p^(k+1)) := by
    apply primitive_top
    · rw [div_pow,← map_pow,hz.pow_eq_one,map_one,div_one]
    · rw [div_pow,← map_pow]
      exact fun e => h ((div_eq_one_iff_eq (pow_ne_zero _ nz)).mp e)
  obtain ⟨j,_,hj⟩ := prim.eq_pow_of_pow_eq_one hz.pow_eq_one
  apply period
  exact (congrArg (σ^m) hj.symm).trans (by rw [map_pow,inv,hj])

theorem primeOrbit_bound [Fact p.Prime] (A : Matrix (Fin d) (Fin d) ℚ)
    {x y : E} (hx : aeval x A.charpoly = 0) (hy : aeval y A.charpoly = 0)
    (hz : IsPrimitiveRoot ((x/y)^n) (p^(k+1))) (σ : E ≃ₐ[ℚ] E)
    (period : ∀ j : ℕ, (σ^j) ((x/y)^n) = ((x/y)^n) → (p^(k+1)).totient ∣ j) :
    (p^(k+1)).totient ≤ d := by
  have hp : p.Prime := Fact.out
  obtain ⟨l,hl,ld,ex⟩ := eigen_period A hx σ
  obtain ⟨m,hm,md,ey⟩ := eigen_period A hy σ
  rw [div_pow] at hz period
  have hx' : (σ^l) (x^n) = x^n := by rw [map_pow,ex]
  have hy' : (σ^m) (y^n) = y^n := by rw [map_pow,ey]
  have nz := hz.ne_zero (pow_ne_zero _ hp.ne_zero)
  have found : (p^(k+1)).totient ∣ l ∨ (p^(k+1)).totient ∣ m := by
    have pd : p^k ∣ (p^(k+1)).totient := by
      rw [Nat.totient_prime_pow_succ hp]
      exact dvd_mul_right _ _
    rcases common_period σ hx' hy' hl hm (fun i hi => dvd_trans pd (period i hi)) with a|b
    · apply prime_catch hz σ period a
      have nx : x^n ≠ 0 := fun h => nz (by rw [h,zero_div])
      rw [map_div₀ (σ^l),hx',div_div_div_cancel_left₀ _ _ nx,map_div₀,hy',
        ← AlgEquiv.mul_apply, ← pow_add, Nat.add_comm, pow_add, AlgEquiv.mul_apply,hy']
    · apply Or.symm
      apply prime_catch hz σ period b
      have ny : y^n ≠ 0 := fun h => nz (by rw [h,div_zero])
      rw [map_div₀ (σ^m),hy',div_div_div_cancel_right₀ ny,map_div₀,hx',
        ← AlgEquiv.mul_apply, ← pow_add, Nat.add_comm, pow_add, AlgEquiv.mul_apply,hx']
  rcases found with a|b
  · exact (Nat.le_of_dvd hl a).trans ld
  · exact (Nat.le_of_dvd hm b).trans md

#check primeOrbit_bound
#print axioms fixed_multiple
#print axioms prime_dvd_lcm
#print axioms common_period
#print axioms lift_fixed
#print axioms climb
#print axioms primitive_top
#print axioms prime_catch
#print axioms primeOrbit_bound
end FastLaw
