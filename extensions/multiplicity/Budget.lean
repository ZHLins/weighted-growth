import FullLength

/- For each primitive order choose the largest multiplicity obtainable
   by repeating one rational block. Factors are ordered. -/
namespace LawBound
noncomputable section

def fits (d t r : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ Nat.Coprime m n ∧ m * n = t ∧
    r * m.totient + n.totient ≤ d

def depths (d t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (d+1)).filter (fits d t)

def depth (d t : ℕ) : ℕ := (depths d t).sup id

theorem depth_mem {d t r : ℕ} : r ∈ depths d t ↔ fits d t r := by
  classical
  rw [depths,Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨m,n,hm,_,_,_,bound⟩ := h
  have le := Nat.mul_le_mul_left r (Nat.totient_pos.mpr hm)
  rw [Nat.mul_one] at le
  omega

theorem depth_ge {d t r : ℕ} (h : fits d t r) : r ≤ depth d t :=
  Finset.le_sup (f:=id) (depth_mem.mpr h)

theorem depth_spec {d t : ℕ} (h : t ∈ orders d) :
    1 ≤ depth d t ∧ fits d t (depth d t) := by
  have h1 : fits d t 1 := by
    simpa only [fits,allowed,one_mul] using (mem_orders.mp h)
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup (depths d t) ⟨1,depth_mem.mpr h1⟩ id
  refine ⟨depth_ge h1,?_⟩
  rw [depth,e]
  exact depth_mem.mp hk

theorem depth_iff {d t r : ℕ} (hr : 0 < r) :
    r ≤ depth d t ↔ fits d t r := by
  refine ⟨fun h => ?_,depth_ge⟩
  have ne : (depths d t).Nonempty := by
    by_contra e
    rw [Finset.not_nonempty_iff_eq_empty] at e
    simp [depth,e] at h
    omega
  obtain ⟨k,hk,e⟩ := Finset.exists_mem_eq_sup (depths d t) ne id
  have le : r ≤ k := by simpa only [depth,e,id] using h
  obtain ⟨m,n,hm,hn,hc,he,hb⟩ := depth_mem.mp hk
  exact ⟨m,n,hm,hn,hc,he,(Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans hb⟩

/-- The dimension budget is exact for these tests, even if the order
    of the product drops. -/
theorem budget_iff {d r : ℕ} {z : ℂ} (hr : 0 < r) :
    r ≤ depth d (orderOf z) ↔ ∃ a b : ℂ, IsOfFinOrder a ∧ IsOfFinOrder b ∧
      r * (minpoly ℚ a).natDegree + (minpoly ℚ b).natDegree ≤ d ∧ z = a*b := by
  rw [depth_iff hr]
  constructor
  · rintro ⟨m,n,hm,hn,hc,heq,hd⟩
    have hz : IsPrimitiveRoot z (m*n) := heq.symm ▸ IsPrimitiveRoot.orderOf z
    have cop : Nat.Coprime (n + m) (orderOf z) := by
      rw [← heq,Nat.coprime_mul_iff_right,Nat.coprime_add_self_left,Nat.coprime_self_add_left]
      exact ⟨hc.symm,hc⟩
    obtain ⟨u, hu⟩ := exists_pow_eq_self_of_coprime cop
    rw [pow_add, mul_pow] at hu
    have hpow {i j : ℕ} (eq : i * j = m * n) : ((z ^ i) ^ u) ^ j = 1 := by
      rw [← pow_mul, mul_comm u j, pow_mul, ← pow_mul z i j, eq, hz.pow_eq_one, one_pow]
    obtain ⟨ha, ha'⟩ := root_degree_bound hm (hpow (mul_comm n m))
    obtain ⟨hb, hb'⟩ := root_degree_bound hn (hpow rfl)
    exact ⟨_, _, ha, hb, (Nat.add_le_add (Nat.mul_le_mul_left _ ha') hb').trans hd, hu.symm⟩
  · rintro ⟨a,b,ha,hb,hd,rfl⟩
    obtain ⟨m,n,hm,hn,hc,he⟩ := split_lcm_divisor ha.orderOf_pos hb.orderOf_pos
      (Commute.all a b).orderOf_mul_dvd_lcm
    refine ⟨m,n,Nat.pos_of_dvd_of_pos hm ha.orderOf_pos,
      Nat.pos_of_dvd_of_pos hn hb.orderOf_pos,hc,he,?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf a) ha.orderOf_pos,
        ← Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf b) hb.orderOf_pos,
        Polynomial.natDegree_cyclotomic, Polynomial.natDegree_cyclotomic] at hd
    exact (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.le_of_dvd (Nat.totient_pos.mpr ha.orderOf_pos) (Nat.totient_dvd_of_dvd hm)))
      (Nat.le_of_dvd (Nat.totient_pos.mpr hb.orderOf_pos) (Nat.totient_dvd_of_dvd hn))).trans hd

#check depth_spec
#check budget_iff
#print axioms depth_spec
#print axioms depth_iff
#print axioms budget_iff
end
end LawBound
