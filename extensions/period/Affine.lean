import SharpPower
namespace FastLaw
variable {E : Type} [Field E] [Algebra ℚ E] {x y : E} {n : ℕ}

theorem cyclotomic_shift (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (τ σ : E ≃ₐ[ℚ] E) (ht : τ x = y) (hs : σ x = x) :
    ∃ g : E ≃ₐ[ℚ] E, g y = (σ y / y)*y ∧ g (σ y / y) = σ y / y ∧ (σ y / y)^n = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  let z := x/y
  let χ := hz.autToPow ℚ
  let g := σ * τ * (τ * σ)⁻¹
  have hχ : χ g = χ (1 : E ≃ₐ[ℚ] E) := by
    simp only [g,map_one,map_mul,map_inv]
    rw [mul_comm (χ σ),mul_inv_cancel]
  have gz : g z = z := by
    exact (hz.autToPow_spec ℚ g).symm.trans
      ((congrArg (fun a : (ZMod n)ˣ => valZ z (a : ZMod n)) hχ).trans (hz.autToPow_spec ℚ 1))
  have gy : g y = σ y := by
    have eq : (τ * σ) x = y := by rw [AlgEquiv.mul_apply,hs,ht]
    calc
      g y = (g * (τ*σ)) x := by exact (congrArg g eq).symm
      _ = σ y := by rw [show g * (τ*σ) = σ * τ by unfold g; rw [mul_assoc,inv_mul_cancel,mul_one],AlgEquiv.mul_apply,ht]
  have nx : x ≠ 0 := fun h => hz.ne_zero hn.ne' (by rw [h,zero_div])
  have ny : y ≠ 0 := fun h => hz.ne_zero hn.ne' (by rw [h,div_zero])
  have ny' := (_root_.map_ne_zero σ).mpr ny
  have e : σ y / y = z / σ z := by
    unfold z
    rw [map_div₀,hs]
    field_simp
  refine ⟨g,by rw [gy,div_mul_cancel₀ _ ny],?_,?_⟩
  · have c : g (σ z) = σ z := by rw [← hz.autToPow_spec ℚ σ,map_pow,gz]
    rw [e,map_div₀,gz,c]
  · have h : z^n = 1 := hz.pow_eq_one
    rw [e,div_pow,← map_pow,h,map_one,div_one]

theorem period_dvd_orbit [Normal ℚ E] (hn : 0 < n) (hz : IsPrimitiveRoot (x/y) n)
    (hfix : ∀ σ : E ≃ₐ[ℚ] E, σ x = x → σ y = y) :
    n.totient ∣ (orb x).ncard := by
  have : NeZero n := ⟨hn.ne'⟩
  let χ := hz.autToPow ℚ
  have bot : fixImage χ x = ⊥ := by
    apply bot_unique
    rintro _ ⟨σ,hσ,rfl⟩
    change χ σ = 1
    apply Units.ext
    apply val_inj hz
    rw [show valZ (x/y) (χ σ : ZMod n) = σ (x/y) from hz.autToPow_spec ℚ σ,
      map_div₀,hσ,hfix σ hσ]
    exact ((hz.autToPow_spec ℚ 1).symm.trans
      (congrArg (fun u : (ZMod n)ˣ => valZ (x/y) (u : ZMod n)) (map_one χ)))
  have eq := orbit_card χ (surjective_chi hz) x
  have co : Nat.card (ZMod n)ˣ = n.totient := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient]
  rw [bot,Subgroup.card_bot,mul_one,co] at eq
  exact ⟨_,eq⟩

#print axioms cyclotomic_shift
#print axioms period_dvd_orbit
end FastLaw
