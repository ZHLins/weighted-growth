import PrimitiveAuto

namespace FastLaw

/- The first three coefficients of (1+u)^n suffice for the order calculation. -/
theorem quadratic (u n : ℕ) : ∃ a b : ℕ, 2*a = n*(n-1) ∧
    (1+u)^n = 1+n*u+a*u^2+b*u^3 := by
  induction n with
  | zero => exact ⟨0,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨a,b,h,e⟩ := ih
    refine ⟨n+a,a+b+b*u,?_,?_⟩
    · rw [Nat.mul_add,h,Nat.add_sub_cancel]
      cases n with
      | zero => simp
      | succ n => rw [Nat.add_sub_cancel]; ring
    · rw [pow_succ,e]
      ring

theorem lift_step {p u : ℕ} (hp : p.Prime) (h : p ∣ u) (hm : p ≠ 2 ∨ p^2 ∣ u) :
    ∃ t : ℕ, (1+u)^p = 1+p*u*(1+p*t) := by
  obtain ⟨a,b,hc,e⟩ := quadratic u p
  have dv : p^2 ∣ a*u := by
    rcases hm with odd|sq
    · have ha := hp.dvd_mul.mp (show p ∣ 2*a from hc.symm ▸ dvd_mul_right p (p-1))
      have hd : ¬ p ∣ 2 := fun d => odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d)
      rw [pow_two]
      exact mul_dvd_mul (ha.resolve_left hd) h
    · exact dvd_mul_of_dvd_right sq _
  obtain ⟨t,ht⟩ := dv
  obtain ⟨c,hc'⟩ := h
  refine ⟨t+b*c^2,?_⟩
  calc
    (1+u)^p = 1+p*u+(a*u)*u+b*u^3 := by rw [e]; ring
    _ = _ := by rw [ht,hc']; ring

theorem principal_lift {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (ha : p ≠ 2 ∨ 2 ≤ m) (n : ℕ) :
    ∃ c : ℕ, (1+p^m)^(p^n) = 1+p^(n+m)*(1+p*c) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    have h : p ∣ p^(n+m)*(1+p*c) :=
      dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : n+m ≠ 0)) _
    have hh : p ≠ 2 ∨ p^2 ∣ p^(n+m)*(1+p*c) :=
      ha.imp_right fun ge => dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
    obtain ⟨t,ht⟩ := lift_step hp h hh
    refine ⟨c+t+p*c*t,?_⟩
    rw [pow_succ p n,pow_mul,hc,ht,show n+1+m = n+m+1 by omega,pow_succ]
    ring

theorem principal_test {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (ha : p ≠ 2 ∨ 2 ≤ m) (n r : ℕ) :
    ((↑(1+p^m : ℕ) : ZMod (p^(r+m)))^(p^n) = 1) ↔ r ≤ n := by
  obtain ⟨c,hc⟩ := principal_lift hp hm ha n
  rw [← Nat.cast_pow,hc,Nat.cast_add,Nat.cast_one,add_eq_left,
    ZMod.natCast_eq_zero_iff]
  constructor
  · intro dv
    by_contra! lt
    have d := dvd_trans (pow_dvd_pow p (show n+m+1 ≤ r+m by omega)) dv
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at d
    have one := (Nat.dvd_add_left (dvd_mul_right p c)).mp d
    exact hp.ne_one (Nat.eq_one_of_dvd_one one)
  · intro h
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem principal_order {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (ha : p ≠ 2 ∨ 2 ≤ m) (n : ℕ) :
    orderOf (↑(1+p^m : ℕ) : ZMod (p^(n+m))) = p^n := by
  have hn := principal_test hp hm ha n n
  have : Fact p.Prime := ⟨hp⟩
  cases n with
  | zero => simp only [pow_zero,pow_one] at hn; rw [hn.mpr le_rfl]; simp
  | succ n =>
    exact orderOf_eq_prime_pow (p:=p) (n:=n)
      (fun eq => Nat.not_succ_le_self n ((principal_test hp hm ha _ _).mp eq)) (hn.mpr le_rfl)

#print axioms principal_order

theorem odd_generator (p k : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2) :
    ∃ u : (ZMod (p^(k+1)))ˣ, orderOf u = (p^(k+1)).totient := by
  have ha : IsUnit (↑(1+p^1 : ℕ) : ZMod (p^(k+1))) := by
    rw [ZMod.isUnit_iff_coprime, pow_one]
    exact Nat.Coprime.pow_right _ (by simp)
  have hA : orderOf ha.unit = p^k := by
    rw [← orderOf_injective _ Units.coeHom_injective ha.unit, Units.coeHom_apply, IsUnit.unit_spec]
    exact principal_order hp.out (by decide) (Or.inl odd) _
  obtain ⟨b,hb⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units,Nat.card_eq_fintype_card,ZMod.card] at hb
  have hc : IsUnit (((b : ZMod p).val : ℕ) : ZMod (p^(k+1))) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right _ (ZMod.val_coe_unit_coprime b))
  have hd : p - 1 ∣ orderOf hc.unit := by
    rw [← hb, orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    have one := congrArg (fun x : (ZMod (p^(k+1)))ˣ =>
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) x.val)
      (pow_orderOf_eq_one hc.unit)
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, IsUnit.unit_spec, map_pow, map_one,
      map_natCast, ZMod.natCast_zmod_val] using one
  let c := hc.unit ^ (orderOf hc.unit / (p-1))
  have hC : orderOf c = p-1 := orderOf_pow_orderOf_div (orderOf_pos hc.unit).ne' hd
  refine ⟨ha.unit*c,?_⟩
  rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,hA,hC,
    Nat.totient_prime_pow_succ hp.out]
  rw [hA,hC]
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_self_sub_right hp.out.pos]
  simp

theorem binary_generator (k : ℕ) :
    ∃ u : (ZMod (2^(k+1)))ˣ, orderOf u = 2^(k-1) := by
  cases k with
  | zero => exact ⟨1,by simp⟩
  | succ k =>
    have h : IsUnit (↑(1+2^2 : ℕ) : ZMod (2^(k+2))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.pow_right _ (by decide))
    refine ⟨h.unit,?_⟩
    rw [← orderOf_injective _ Units.coeHom_injective h.unit, Units.coeHom_apply, IsUnit.unit_spec,
      Nat.add_sub_cancel]
    exact principal_order Nat.prime_two (by decide) (Or.inr le_rfl) k

#print axioms odd_generator
#print axioms binary_generator

open Polynomial

theorem unit_orbit {p : ℕ} (hpos : 0 < p) {E : Type} [Field E] [a : Algebra ℚ E]
    [norm : Normal ℚ E] {z : E} (hz : IsPrimitiveRoot z p) (u : (ZMod p)ˣ) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ k : ℕ, (σ ^ k) z = z → orderOf u ∣ k := by
  have : NeZero p := ⟨hpos.ne'⟩
  let r := (u : ZMod p).val
  have hr : IsPrimitiveRoot (z^r) p := hz.pow_of_coprime r (ZMod.val_coe_unit_coprime u)
  have mm : minpoly ℚ z = minpoly ℚ (z^r) := by
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    let std : Algebra ℚ E := by clear norm a; infer_instance
    rw [Subsingleton.elim a std, ← cyclotomic_eq_minpoly_rat hz hpos,
      ← cyclotomic_eq_minpoly_rat hr hpos]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) z)
    (x:=z^r) (by rw [mm]; exact minpoly.aeval ℚ _)
  refine ⟨σ, fun k hk => ?_⟩
  have orbit (n : ℕ) : (σ ^ n) z = z^(r^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hpos,hz.pow_eq_one⟩
  have mod : r ^ k ≡ 1 [MOD p] := by
    rw [hz.eq_orderOf, ← hfin.pow_eq_pow_iff_modEq, pow_one, ← orbit, hk]
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  rw [orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  simpa [r] using cast


theorem oddOrbit (p k : ℕ) [hp : Fact p.Prime] (odd : p ≠ 2)
    {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E]
    {z : E} (hz : IsPrimitiveRoot z (p^(k+1))) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ j : ℕ, (σ ^ j) z = z → (p^(k+1)).totient ∣ j := by
  obtain ⟨u,hu⟩ := odd_generator p k odd
  rw [← hu]
  exact unit_orbit (pow_pos hp.out.pos _) hz u

theorem twoOrbit (k : ℕ)
    {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E]
    {z : E} (hz : IsPrimitiveRoot z (2^(k+1))) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ j : ℕ, (σ ^ j) z = z → 2^(k-1) ∣ j := by
  obtain ⟨u,hu⟩ := binary_generator k
  rw [← hu]
  exact unit_orbit (pow_pos (by decide) _) hz u

#check oddOrbit
#check twoOrbit
#print axioms unit_orbit
#print axioms oddOrbit
#print axioms twoOrbit
end FastLaw
