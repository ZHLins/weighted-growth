import ShortPower
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace FastLaw
open Polynomial

theorem primitiveAuto (p : ℕ) [hp : Fact p.Prime] {E : Type} [Field E] [a : Algebra ℚ E]
    [norm : Normal ℚ E] {z : E} (hz : IsPrimitiveRoot z p) :
    ∃ σ : E ≃ₐ[ℚ] E, ∀ k : ℕ, (σ ^ k) z = z → p-1 ∣ k := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card,ZMod.card] at hu
  let r := (u : ZMod p).val
  have hr : IsPrimitiveRoot (z^r) p := hz.pow_of_coprime r (ZMod.val_coe_unit_coprime u)
  have mm : minpoly ℚ z = minpoly ℚ (z^r) := by
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    let std : Algebra ℚ E := by clear norm a; infer_instance
    rw [Subsingleton.elim a std, ← cyclotomic_eq_minpoly_rat hz hp.out.pos,
      ← cyclotomic_eq_minpoly_rat hr hp.out.pos]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) z)
    (x:=z^r) (by rw [mm]; exact minpoly.aeval ℚ _)
  refine ⟨σ, fun k hk => ?_⟩
  have orbit (n : ℕ) : (σ ^ n) z = z^(r^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, pow_succ]
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.out.pos,hz.pow_eq_one⟩
  have mod : r ^ k ≡ 1 [MOD p] := by
    rw [hz.eq_orderOf, ← hfin.pow_eq_pow_iff_modEq, pow_one, ← orbit, hk]
  have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  rw [← hu, orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  simpa [r] using cast

#check primitiveAuto
#print axioms primitiveAuto
end FastLaw
