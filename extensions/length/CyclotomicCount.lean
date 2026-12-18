import FiniteBalls
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace LawBound

/-- Products of two roots of unity whose rational degrees fit in dimension `d`. -/
def realizable (d : ℕ) (z : ℂ) : Prop :=
  ∃ a b : ℂ, IsOfFinOrder a ∧ IsOfFinOrder b ∧
    (minpoly ℚ a).natDegree + (minpoly ℚ b).natDegree ≤ d ∧ z = a * b

theorem root_degree_bound {m : ℕ} {x : ℂ} (hm : 0 < m) (hx : x ^ m = 1) :
    IsOfFinOrder x ∧ (minpoly ℚ x).natDegree ≤ m.totient := by
  have ht : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hx⟩
  refine ⟨ht, ?_⟩
  rw [← Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf x) ht.orderOf_pos,
      Polynomial.natDegree_cyclotomic]
  exact Nat.le_of_dvd (Nat.totient_pos.mpr hm)
    (Nat.totient_dvd_of_dvd (orderOf_dvd_of_pow_eq_one hx))

/-- For coprime `m,n`, the exponent `n + m` is invertible modulo `m * n`.
Raising both factors of `z ^ n * z ^ m` to a common power recovers `z`. -/
theorem realizable_primitive {d m n : ℕ} {z : ℂ}
    (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (hd : m.totient + n.totient ≤ d) (hz : IsPrimitiveRoot z (m * n)) :
    realizable d z := by
  have cop : Nat.Coprime (n + m) (orderOf z) := by
    rw [← hz.eq_orderOf, Nat.coprime_mul_iff_right, Nat.coprime_add_self_left,
      Nat.coprime_self_add_left]
    exact ⟨hc.symm, hc⟩
  obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime cop
  rw [pow_add, mul_pow] at hu
  have hpow {i j : ℕ} (eq : i * j = m * n) : ((z ^ i) ^ u) ^ j = 1 := by
    rw [← pow_mul, mul_comm u j, pow_mul, ← pow_mul z i j, eq, hz.pow_eq_one, one_pow]
  obtain ⟨ha, ha'⟩ := root_degree_bound hm (hpow (mul_comm n m))
  obtain ⟨hb, hb'⟩ := root_degree_bound hn (hpow rfl)
  exact ⟨_, _, ha, hb, (Nat.add_le_add ha' hb').trans hd, hu.symm⟩

/-- Count all primitive roots of the selected orders, with no multiplicities. -/
theorem cyclotomic_count {d : ℕ} (T : Finset ℕ)
    (hT : ∀ t ∈ T, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧
      m * n = t ∧ m.totient + n.totient ≤ d) :
    ∃ S : Finset ℂ, (∀ z ∈ S, realizable d z) ∧ S.card = ∑ t ∈ T, t.totient := by
  classical
  refine ⟨T.biUnion (fun t => primitiveRoots t ℂ), ?_, ?_⟩
  · intro z hz
    obtain ⟨t, ht, hzt⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨m, n, hm, hn, hc, rfl, hd⟩ := hT t ht
    exact realizable_primitive hm hn hc hd (isPrimitiveRoot_of_mem_primitiveRoots hzt)
  · rw [Finset.card_biUnion (by
      intro i _ j _ hij
      exact IsPrimitiveRoot.disjoint hij)]
    simp only [Complex.card_primitiveRoots]

#check cyclotomic_count
#print axioms root_degree_bound
#print axioms realizable_primitive
#print axioms cyclotomic_count

end LawBound
