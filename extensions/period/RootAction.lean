import PrimitiveAuto
namespace FastLaw
open Polynomial
variable {q : ℕ} [NeZero q] {E : Type} [Field E] {z : E}
noncomputable section

def valZ (z : E) (j : ZMod q) := z ^ j.val

theorem val_coe (hz : IsPrimitiveRoot z q) (m : ℕ) :
    valZ z (m : ZMod q) = z^m := by
  unfold valZ
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q,NeZero.pos _,hz.pow_eq_one⟩
  rw [hfin.pow_eq_pow_iff_modEq,← hz.eq_orderOf,ZMod.val_natCast]
  exact Nat.mod_mod _ _

theorem val_inj (hz : IsPrimitiveRoot z q) : Function.Injective (valZ (q:=q) z) := by
  intro i j h
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨q,NeZero.pos _,hz.pow_eq_one⟩
  have he := hfin.pow_eq_pow_iff_modEq.mp h
  rw [← hz.eq_orderOf] at he
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

theorem val_add (hz : IsPrimitiveRoot z q) (i j : ZMod q) :
    valZ z (i+j) = valZ z i * valZ z j := by
  have he := val_coe hz (i.val+j.val)
  simpa [pow_add,valZ] using he

theorem val_sub (hz : IsPrimitiveRoot z q) (i j : ZMod q) :
    valZ z (i-j) = valZ z i / valZ z j := by
  have ne : valZ z j ≠ 0 := pow_ne_zero _ (hz.ne_zero (NeZero.ne q))
  rw [eq_div_iff ne,← val_add hz,sub_add_cancel]

variable [a : Algebra ℚ E]
theorem map_val (hz : IsPrimitiveRoot z q) (σ : E ≃ₐ[ℚ] E) (i : ZMod q) :
    σ (valZ z i) = valZ z (((hz.autToPow ℚ σ : (ZMod q)ˣ) : ZMod q) * i) := by
  let u : ZMod q := hz.autToPow ℚ σ
  have he := val_coe hz (u.val * i.val)
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,pow_mul] at he
  rw [he]
  unfold valZ
  rw [map_pow,← hz.autToPow_spec ℚ σ]

theorem surjective_chi [norm : Normal ℚ E] (hz : IsPrimitiveRoot z q) :
    Function.Surjective (hz.autToPow ℚ) := by
  intro u
  let r := (u : ZMod q).val
  have hr : IsPrimitiveRoot (z^r) q := hz.pow_of_coprime r (ZMod.val_coe_unit_coprime u)
  have mm : minpoly ℚ z = minpoly ℚ (z^r) := by
    have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
    let std : Algebra ℚ E := by clear surjective_chi norm a; infer_instance
    rw [Subsingleton.elim a std, ← cyclotomic_eq_minpoly_rat hz (NeZero.pos q),
      ← cyclotomic_eq_minpoly_rat hr (NeZero.pos q)]
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) z)
    (x:=z^r) (by rw [mm]; exact minpoly.aeval ℚ _)
  exact ⟨σ,Units.ext (val_inj hz ((hz.autToPow_spec ℚ σ).trans hσ))⟩

#print axioms val_coe
#print axioms val_inj
#print axioms val_add
#print axioms val_sub
#print axioms map_val
#print axioms surjective_chi
end
end FastLaw
