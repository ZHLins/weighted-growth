import SharpPower

namespace FastLaw
open Polynomial

variable {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E]
variable {x y : E} {n : ℕ} {P : ℚ[X]}

/-- When the two stabilizer images are nested, one orbit alone pays
for the entire cyclotomic degree. -/
theorem nested_orbits [NeZero n] (hz : IsPrimitiveRoot (x/y) n) (fy : (orb y).Finite)
    (sub : fixImage (hz.autToPow ℚ) x ≤ fixImage (hz.autToPow ℚ) y) :
    n.totient ≤ (orb x).ncard := by
  let χ := hz.autToPow ℚ
  have small : Nat.card (fixImage χ x) ≤ (fiber χ y).ncard := by
    have h : Nat.card (fixImage χ x ⊓ fixImage χ y : Subgroup (ZMod n)ˣ) ≤
        (fiber χ y).ncard := meet_bound hz fy
    rw [inf_eq_left.mpr sub] at h
    exact h
  have fe : (fiber χ x).ncard = (fiber χ y).ncard := fiber_equal hz
  have eq := orbit_card χ (surjective_chi hz) x
  have size : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  rw [size,fe] at eq
  have finite : (fiber χ y).Finite := fy.subset (by
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩)
  have pos : 0 < (fiber χ y).ncard := (Set.ncard_pos finite).mpr ⟨y,⟨1,rfl⟩⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← eq]
  exact Nat.mul_le_mul_left _ small

omit [Normal ℚ E] in
theorem minimal_split (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (minimal : ∀ σ : E ≃ₐ[ℚ] E, σ x = x → ∀ j : ℕ,
      1 < j → j ∣ n → IsPrimitiveRoot (σ y / y) j → j = n) :
    (∀ σ : E ≃ₐ[ℚ] E, σ x = x → σ y = y) ∨
    ∃ σ : E ≃ₐ[ℚ] E, σ x = x ∧ IsPrimitiveRoot (σ y/y) n := by
  by_cases all : ∀ σ : E ≃ₐ[ℚ] E, σ x = x → σ y = y
  · exact Or.inl all
  right
  push Not at all
  obtain ⟨σ,hσ,ne⟩ := all
  have ny : y ≠ 0 := fun h => hz.ne_zero hn.ne' (by rw [h,div_zero])
  have unit : (σ y / y)^n = 1 := by
    have e := hz.pow_eq_one
    rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ ny)] at e
    rw [div_pow,← map_pow,← e,map_pow,hσ,div_self (pow_ne_zero _ (by
      intro h
      exact hz.ne_zero hn.ne' (by rw [h,zero_div])))]
  have fin := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,unit⟩
  have two : 1 < orderOf (σ y / y) := by
    have pos := fin.orderOf_pos
    by_contra h
    have one : orderOf (σ y / y) = 1 := by omega
    have eq := pow_orderOf_eq_one (σ y / y)
    rw [one,pow_one,div_eq_one_iff_eq ny] at eq
    exact ne eq
  have prim : IsPrimitiveRoot (σ y / y) n := by
    have h := IsPrimitiveRoot.orderOf (σ y / y)
    rwa [minimal σ hσ _ two (orderOf_dvd_of_pow_eq_one unit) h] at h
  exact ⟨σ,hσ,prim⟩

/-- Only quotients of conjugates of y by y obtained by fixing x
need be checked in the minimality condition. -/
theorem minimal_orbit (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (fy : (orb y).Finite)
    (minimal : ∀ σ : E ≃ₐ[ℚ] E, σ x = x → ∀ j : ℕ,
      1 < j → j ∣ n → IsPrimitiveRoot (σ y / y) j → j = n) :
    n.totient ≤ (orb x).ncard ∨ n.totient ≤ (orb y).ncard := by
  have : NeZero n := ⟨hn.ne'⟩
  rcases minimal_split hn hz minimal with all|⟨σ,_,prim⟩
  · left
    apply nested_orbits hz fy
    rintro _ ⟨σ,hσ,rfl⟩
    exact ⟨σ,all σ hσ,rfl⟩
  right
  have share : ¬ Disjoint (orb (σ y)) (orb y) :=
    Set.not_disjoint_iff_nonempty_inter.mpr ⟨σ y,⟨1,rfl⟩,⟨σ,rfl⟩⟩
  have eq := same_image (prim.autToPow ℚ) share
  have h := nested_orbits prim fy eq.le
  have sub : orb (σ y) ⊆ orb y := by
    rintro _ ⟨g,rfl⟩
    exact ⟨g*σ,rfl⟩
  exact h.trans (Set.ncard_le_ncard sub fy)

theorem least_order_degree (hP : P ≠ 0) (hx : aeval x P = 0) (hy : aeval y P = 0)
    (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (hmin : ∀ a b : E, aeval a P = 0 → aeval b P = 0 → a ≠ 0 → b ≠ 0 →
      ∀ j : ℕ, 1 < j → j ∣ n → IsPrimitiveRoot (a/b) j → j = n) :
    n.totient ≤ P.natDegree := by
  have part {z : E} (h : aeval z P = 0) : orb z ⊆ P.rootSet E := by
    rintro _ ⟨g,rfl⟩
    exact (mem_rootSet_of_ne hP).mpr (by rw [aeval_algHom_apply,h,map_zero])
  have fy := (P.rootSet_finite E).subset (part hy)
  have bound {z : E} (h : aeval z P = 0) : (orb z).ncard ≤ P.natDegree :=
    (Set.ncard_le_ncard (part h) (P.rootSet_finite E)).trans (P.ncard_rootSet_le E)
  have ny : y ≠ 0 := fun h => hz.ne_zero hn.ne' (by rw [h,div_zero])
  have o := minimal_orbit hn hz fy (fun σ _ =>
    hmin (σ y) y (by rw [aeval_algHom_apply,hy,map_zero]) hy ((_root_.map_ne_zero σ).mpr ny) ny)
  exact o.elim (fun a => a.trans (bound hx)) (fun a => a.trans (bound hy))

#check minimal_split
#check minimal_orbit
#check least_order_degree
#print axioms nested_orbits
#print axioms minimal_split
#print axioms minimal_orbit
#print axioms least_order_degree
end FastLaw
