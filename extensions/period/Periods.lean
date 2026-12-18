import ShortPower

namespace FastLaw
open Polynomial
variable {E : Type} [Field E] [Algebra ℚ E] {d p n : ℕ}

/-- A single rational eigenvalue orbit under any chosen automorphism
has positive period bounded by the matrix size. -/
theorem eigen_period (A : Matrix (Fin d) (Fin d) ℚ)
    {x : E} (hx : aeval x A.charpoly = 0) (σ : E ≃ₐ[ℚ] E) :
    ∃ k : ℕ, 0 < k ∧ k ≤ d ∧ (σ^k) x = x := by
  classical
  let S := (A.charpoly.aroots E).toFinset
  have size : S.card < (Finset.range (d+1)).card := by
    rw [Finset.card_range]
    apply Nat.lt_succ_of_le
    apply (Multiset.toFinset_card_le _).trans
    have le := A.charpoly.card_roots_map_le_natDegree (f := algebraMap ℚ E)
    rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin] at le
    exact le
  let f := fun i : ℕ => (σ^i) x
  have maps : Set.MapsTo f (Finset.range (d+1)) S := by
    intro i _
    apply Multiset.mem_toFinset.mpr
    exact mem_aroots.mpr ⟨A.charpoly_monic.ne_zero, by
      dsimp only [f]
      rw [aeval_algHom_apply, hx, map_zero]⟩
  obtain ⟨i, hi, j, hj, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to size maps
  have step (a b : ℕ) (ab : a < b) (e : f a = f b) : (σ^(b-a)) x = x := by
    apply (σ^a).injective
    change (σ^a * σ^(b-a)) x = (σ^a) x
    rw [← pow_add, Nat.add_sub_of_le ab.le]
    exact e.symm
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨j-i,by omega,by omega,step i j h eq⟩
  · exact ⟨i-j,by omega,by omega,step j i h eq.symm⟩

/-- The multiplier period on the prime root divides one individual
eigenvalue period. Taking the product of two periods would lose a factor d. -/
theorem ratio_period [Fact p.Prime] {a b : E} (hz : IsPrimitiveRoot (a/b) p)
    (σ : E ≃ₐ[ℚ] E) {l m : ℕ} (ha : (σ^l) a = a) (hb : (σ^m) b = b) :
    (σ^l) (a/b) = a/b ∨ (σ^m) (a/b) = a/b := by
  have hp : p.Prime := Fact.out
  let z := a/b
  have nz : z ≠ 0 := hz.ne_zero hp.ne_zero
  have nb : b ≠ 0 := by
    intro eq
    exact nz (by simp [z,eq])
  by_cases h : (σ^m) z = z
  · exact Or.inr h
  left
  let w := (σ^m) z / z
  have hw : IsPrimitiveRoot w p := by
    apply isPrimitiveRoot_of_mem_nthRootsFinset hp
    · apply (mem_nthRootsFinset hp.pos 1).mpr
      have zh : z ^ p = 1 := hz.pow_eq_one
      unfold w
      rw [div_pow, ← map_pow, zh, map_one,div_one]
    · exact fun e => h ((div_eq_one_iff_eq nz).mp e)
  have commute : (σ^l) ((σ^m) a) = (σ^m) a := by
    change (σ^l * σ^m) a = _
    rw [← pow_add,Nat.add_comm,pow_add]
    change (σ^m) ((σ^l) a) = _
    rw [ha]
  have inv : (σ^l) w = w := by
    have e : w = (σ^m) a / a := by
      unfold w z
      rw [map_div₀,hb,div_div_div_cancel_right₀ nb]
    rw [e,map_div₀,commute,ha]
  obtain ⟨j,_,hj⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
  rw [← hj, map_pow, inv]

theorem period_bound [Fact p.Prime] (A : Matrix (Fin d) (Fin d) ℚ)
    {x y : E} (hx : aeval x A.charpoly = 0) (hy : aeval y A.charpoly = 0)
    (hz : IsPrimitiveRoot ((x/y)^n) p) (σ : E ≃ₐ[ℚ] E)
    (period : ∀ k : ℕ, (σ^k) ((x/y)^n) = ((x/y)^n) → p-1 ∣ k) :
    p-1 ≤ d := by
  obtain ⟨l,hl,ld,ex⟩ := eigen_period A hx σ
  obtain ⟨m,hm,md,ey⟩ := eigen_period A hy σ
  rw [div_pow] at hz period
  rcases ratio_period hz σ (l:=l) (m:=m) (by rw [map_pow,ex]) (by rw [map_pow,ey]) with a|b
  · exact (Nat.le_of_dvd hl (period l a)).trans ld
  · exact (Nat.le_of_dvd hm (period m b)).trans md

#check period_bound
#print axioms eigen_period
#print axioms ratio_period
#print axioms period_bound
end FastLaw
