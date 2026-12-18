import ExpUpper

namespace FastLaw

/-- The least simultaneous multiple for cyclotomic degrees at most d. -/
def B (d : ℕ) : ℕ :=
  ((Finset.Icc 1 (2*d)).filter (fun j => j.totient ≤ d)).lcm id

theorem B_dvd {d j : ℕ} (pos : 0 < j) (ht : j.totient ≤ d) : j ∣ B d := by
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p n hp hn =>
    have upper : p^n ≤ 2*d := by
      refine le_trans ?_ (Nat.mul_le_mul_left 2 ht)
      cases n with
      | zero => contradiction
      | succ n =>
        have two := hp.two_le
        rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
    exact Finset.dvd_lcm (f := id) (b := p^n)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,upper⟩,ht⟩)
  | coprime a b ha hb h ia ib =>
    have sub : ∀ k, k ∣ a*b → k.totient ≤ d :=
      fun k hk => (Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd hk)).trans ht
    exact h.mul_dvd_of_dvd_of_dvd
      (ia (by omega) (sub a (dvd_mul_right _ _)))
      (ib (by omega) (sub b (dvd_mul_left _ _)))

theorem Bpos (d : ℕ) : 0 < B d := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1

theorem least_B {d n : ℕ} :
    B d ∣ n ↔ ∀ j : ℕ, 0 < j → j.totient ≤ d → j ∣ n := by
  constructor
  · exact fun dvd _ pos bound => dvd_trans (B_dvd pos bound) dvd
  · intro h
    refine Finset.lcm_dvd ?_
    intro j hj
    obtain ⟨mem,ht⟩ := Finset.mem_filter.mp hj
    exact h j (Finset.mem_Icc.mp mem).1 ht

theorem B_upper (d : ℕ) : B d ≤ 2^(4*d) := by
  obtain ⟨P,hP,size,cover⟩ := ShortLaw.small_multiple (2*d)
  have dvd : B d ∣ P := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    exact cover i lo up
  rw [← mul_assoc] at size
  exact (Nat.le_of_dvd hP dvd).trans size

def R (d : ℕ) := Nat.gcd (ShortLaw.Q d) (2*B d)

theorem Rpos (d : ℕ) : 0 < R d := Nat.gcd_pos_of_pos_left _ (ShortLaw.Qpos d)

theorem R_Q (d : ℕ) : R d ∣ ShortLaw.Q d := Nat.gcd_dvd_left _ _

theorem R_B (d : ℕ) : R d ∣ 2*B d := Nat.gcd_dvd_right _ _

theorem R_upper (d : ℕ) : R d ≤ 2^(4*d+1) := by
  have := Bpos d
  exact (Nat.le_of_dvd (by positivity) (R_B d)).trans
    (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (B_upper d))

#print axioms B_dvd
#print axioms least_B
#print axioms B_upper
#print axioms Rpos
#print axioms R_Q
#print axioms R_B
#print axioms R_upper
end FastLaw
