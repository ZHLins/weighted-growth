import CyclotomicCount
import Mathlib.Data.Nat.Factorization.LCM

namespace LawBound

/-- A divisor of an lcm splits into coprime factors dividing the two entries.
Assign each prime power of the lcm to one entry attaining its exponent,
then restrict the two factors to the given divisor. -/
theorem split_lcm_divisor {r s t : ℕ} (hr : 0 < r) (hs : 0 < s) (ht : t ∣ Nat.lcm r s) :
    ∃ m n : ℕ, m ∣ r ∧ n ∣ s ∧ Nat.Coprime m n ∧ m * n = t := by
  rw [← Nat.factorizationLCMLeft_mul_factorizationLCMRight hr.ne' hs.ne'] at ht
  obtain ⟨m, n, hm, hn, eq⟩ := dvd_mul.mp ht
  exact ⟨m, n, hm.trans (Nat.factorizationLCMLeft_dvd_left r s),
    hn.trans (Nat.factorizationLCMRight_dvd_right r s),
    Nat.Coprime.of_dvd hm hn (Nat.coprime_factorizationLCMLeft_factorizationLCMRight r s),
    eq.symm⟩

/-- A product may have order strictly smaller than the lcm of the two orders.
Even after cancellation, its order admits a coprime split within the degree budget. -/
theorem realizable_order {d : ℕ} {z : ℂ} (hz : realizable d z) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m * n = orderOf z ∧
      m.totient + n.totient ≤ d := by
  obtain ⟨a, b, ha, hb, hd, rfl⟩ := hz
  obtain ⟨m, n, hm, hn, hc, heq⟩ := split_lcm_divisor ha.orderOf_pos hb.orderOf_pos
    (Commute.all a b).orderOf_mul_dvd_lcm
  refine ⟨m, n, Nat.pos_of_dvd_of_pos hm ha.orderOf_pos,
    Nat.pos_of_dvd_of_pos hn hb.orderOf_pos, hc, heq, ?_⟩
  rw [← Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf a) ha.orderOf_pos,
      ← Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf b) hb.orderOf_pos,
      Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hd
  exact (Nat.add_le_add
    (Nat.le_of_dvd (Nat.totient_pos.mpr ha.orderOf_pos) (Nat.totient_dvd_of_dvd hm))
    (Nat.le_of_dvd (Nat.totient_pos.mpr hb.orderOf_pos) (Nat.totient_dvd_of_dvd hn))).trans hd

/-- The exact order criterion, with no torsion hypothesis on the input. -/
theorem realizable_iff_order {d : ℕ} {z : ℂ} :
    realizable d z ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = orderOf z ∧ m.totient + n.totient ≤ d := by
  refine ⟨realizable_order, ?_⟩
  rintro ⟨m, n, hm, hn, hc, heq, hd⟩
  exact realizable_primitive hm hn hc hd (heq.symm ▸ IsPrimitiveRoot.orderOf z)

#check realizable_iff_order
#print axioms split_lcm_divisor
#print axioms realizable_order
#print axioms realizable_iff_order

end LawBound
