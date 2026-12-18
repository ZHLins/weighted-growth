import OrbitAuto

namespace FastLaw
open Subgroup

/-- An index-two cyclic subgroup of 2-power order forces one stabilizer
to meet the other substantially, unless the latter exits that subgroup. -/
theorem chain_bound {G : Type} [CommGroup G] [Finite G]
    (A B C : Subgroup G) [IsCyclic C] (k t : ℕ)
    (size : Nat.card C = 2^k) (idx : C.index = 2)
    (ab : Nat.card (A ⊓ B : Subgroup G) ≤ t) (bt : t < Nat.card B)
    (bc : B ≤ C) : Nat.card A ≤ 2*t := by
  have cards (U : Subgroup C) : ∃ j, Nat.card U = 2^j := by
    have h := U.card_subgroup_dvd_card
    rw [size] at h
    obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
    exact ⟨j,e⟩
  obtain ⟨a,ha⟩ := cards (A.subgroupOf C)
  obtain ⟨b,hb⟩ := cards (B.subgroupOf C)
  by_cases h : b ≤ a
  · have inclusion : B.subgroupOf C ≤ A.subgroupOf C := by
      rw [IsCyclic.subgroup_le_iff_card_dvd, ha, hb]
      exact pow_dvd_pow 2 h
    have ba : B ≤ A := fun x hx => @inclusion ⟨x,bc hx⟩ hx
    rw [inf_of_le_right ba] at ab
    exact False.elim (bt.not_ge ab)
  · have inclusion : A.subgroupOf C ≤ B.subgroupOf C := by
      rw [IsCyclic.subgroup_le_iff_card_dvd, ha, hb]
      exact pow_dvd_pow 2 (le_of_not_ge h)
    have ca : C ⊓ A ≤ A ⊓ B := fun x hx => ⟨hx.2,@inclusion ⟨x,hx.1⟩ hx.2⟩
    have small := (card_le_of_le ca).trans ab
    have div := relIndex_dvd_index_of_normal C A
    rw [idx] at div
    calc
      Nat.card A = C.relIndex A * Nat.card (C ⊓ A : Subgroup G) := (relIndex_mul_card C A).symm
      _ ≤ 2*t := Nat.mul_le_mul (Nat.le_of_dvd (by decide) div) small

theorem units_count (k : ℕ) : Nat.card (ZMod (2^(k+1)))ˣ = 2^k := by
  rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ Nat.prime_two]
  simp

theorem principal_units (n : ℕ) :
    ∃ C : Subgroup (ZMod (2^(n+2)))ˣ, IsCyclic C ∧ Nat.card C = 2^n ∧
      C.index = 2 ∧ ∀ b : (ZMod (2^(n+2)))ˣ, b ∉ C → (b : ZMod (2^(n+2))).val % 4 ≠ 1 := by
  have h : IsUnit (↑(1+2^2 : ℕ) : ZMod (2^(n+2))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right _ (by decide))
  let C := zpowers h.unit
  have size : Nat.card C = 2^n := by
    rw [show C = zpowers h.unit from rfl,Nat.card_zpowers, ← orderOf_injective _
      Units.coeHom_injective h.unit,Units.coeHom_apply,IsUnit.unit_spec]
    exact principal_order Nat.prime_two (by decide) (Or.inr le_rfl) n
  have idx : C.index = 2 := by
    have hi := C.card_mul_index
    rw [size, units_count (n+1),pow_succ 2 n] at hi
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) _) hi
  refine ⟨C,inferInstance,size,idx,?_⟩
  let f := ZMod.castHom (show 4 ∣ 2^(n+2) from pow_dvd_pow 2 (show 2 ≤ n+2 by omega)) (ZMod 4)
  let R := Units.map f.toMonoidHom
  have sub : C ≤ R.ker := by
    apply zpowers_le.mpr
    apply Units.ext
    change f h.unit.val = 1
    rw [IsUnit.unit_spec, map_natCast]
    decide
  have nt : R.ker.index ≠ 1 := by
    intro e
    have hm : (-1 : (ZMod (2^(n+2)))ˣ) ∈ R.ker := index_eq_one.mp e ▸ mem_top _
    change R (-1) = 1 at hm
    have eq := congrArg Units.val hm
    change f (-1) = 1 at eq
    rw [map_neg,map_one] at eq
    exact (by decide : (-1 : ZMod 4) ≠ 1) eq
  have dv := index_dvd_of_le sub
  rw [idx] at dv
  have i : R.ker.index = 2 := (Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left nt
  have ce : C = R.ker := Subgroup.eq_of_index_dvd_index sub (by rw [i,idx])
  intro b hb e
  apply hb
  rw [ce]
  apply Units.ext
  change f b.val = 1
  rw [← ZMod.natCast_zmod_val b.val,map_natCast,← Nat.cast_one (R:=ZMod 4),
    ZMod.natCast_eq_natCast_iff]
  exact e

#print axioms chain_bound
#print axioms principal_units

theorem double_kernel (k : ℕ) (x : ZMod (2^(k+1))) (h : x*2=0) :
    x = 0 ∨ x = 2^k := by
  have dv : 2^(k+1) ∣ x.val * 2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_ofNat]
    exact h
  have hi := x.val_lt
  have dv : 2^k ∣ x.val := by
    apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 2)).mp
    rw [← pow_succ]
    exact dv
  obtain ⟨u,hu⟩ := dv
  have small : u < 2 := Nat.lt_of_mul_lt_mul_left
    (show 2^k*u < 2^k*2 by rw [← hu, ← pow_succ]; exact hi)
  cases u with
  | zero =>
    left
    rw [← ZMod.natCast_zmod_val x,hu,mul_zero,Nat.cast_zero]
  | succ u =>
    right
    rw [← ZMod.natCast_zmod_val x,hu,show u+1=1 by omega,mul_one,Nat.cast_pow,Nat.cast_ofNat]

theorem two_fibers (k : ℕ) (b : (ZMod (2^(k+1)))ˣ)
    (hb : (b : ZMod (2^(k+1))).val % 4 ≠ 1)
    (u v : (ZMod (2^(k+1)))ˣ)
    (eq : ((u : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1) =
      ((v : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1)) :
    (u : ZMod (2^(k+1)))=v ∨ (u : ZMod (2^(k+1)))=v+2^k := by
  let a := (b : ZMod (2^(k+1))).val
  have cop : a.Coprime 2 := (Nat.coprime_pow_right_iff (by omega : 0 < k+1) a 2).mp
    (ZMod.val_coe_unit_coprime b)
  have odd : ¬ 2 ∣ a := Nat.prime_two.coprime_iff_not_dvd.mp cop.symm
  change a % 4 ≠ 1 at hb
  have co : (a/2).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  let y := (↑(a/2) : ZMod (2^(k+1)))
  have hy : IsUnit y := (ZMod.isUnit_iff_coprime _ _).mpr (co.pow_right _)
  have e : (b : ZMod (2^(k+1)))-1 = 2*y := by
    have ex := congrArg (fun n : ℕ => (n : ZMod (2^(k+1))))
      (show 2*(a/2)+1 = a by omega)
    change (↑(2*(a/2)+1 : ℕ) : ZMod (2^(k+1))) = (↑a : ZMod (2^(k+1))) at ex
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
      show (↑a : ZMod (2^(k+1))) = b from ZMod.natCast_zmod_val _] at ex
    exact (sub_eq_iff_eq_add.mpr ex.symm)
  rw [e, ← mul_assoc, ← mul_assoc, hy.mul_left_inj] at eq
  have h2 : ((u : ZMod (2^(k+1)))-v)*2=0 := by
    rw [sub_mul,sub_eq_zero]
    simpa only [sub_mul,sub_left_inj] using eq
  rcases double_kernel k _ h2 with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  · exact Or.inr ((sub_eq_iff_eq_add.mp he).trans (add_comm _ _))

theorem unit_chain (k t : ℕ) (A B : Subgroup (ZMod (2^(k+1)))ˣ)
    (ab : Nat.card (A ⊓ B : Subgroup (ZMod (2^(k+1)))ˣ) ≤ t) (bt : t < Nat.card B) :
    Nat.card A ≤ 2*t ∨ ∃ b : (ZMod (2^(k+1)))ˣ, b∈B ∧ ∀ u v : (ZMod (2^(k+1)))ˣ,
      ((u : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1) =
        ((v : ZMod (2^(k+1)))-1)*((b : ZMod (2^(k+1)))-1) →
      (u : ZMod (2^(k+1)))=v ∨ (u : ZMod (2^(k+1)))=v+2^k := by
  cases k with
  | zero =>
    left
    have bound := B.card_le_card_group
    rw [units_count 0] at bound
    have pos : 0 < Nat.card ↥(A ⊓ B : Subgroup (ZMod (2^(0+1)))ˣ) := Nat.card_pos
    omega
  | succ n =>
    obtain ⟨C,cyc,size,idx,gap⟩ := principal_units n
    by_cases sub : B ≤ C
    · exact Or.inl (chain_bound A B C n t size idx ab bt sub)
    · obtain ⟨b,hb,bc⟩ := Set.not_subset.mp (show ¬ (B : Set (ZMod (2^(n+2)))ˣ) ⊆ (C : Set (ZMod (2^(n+2)))ˣ) from sub)
      exact Or.inr ⟨b,hb,two_fibers (n+1) b (gap b bc)⟩

#check unit_chain
#print axioms double_kernel
#print axioms two_fibers
#print axioms unit_chain
end FastLaw
