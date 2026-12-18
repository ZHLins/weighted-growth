import OrbitCard
import RootAction

namespace FastLaw
variable {q : ℕ} [NeZero q] {E : Type} [Field E] [Algebra ℚ E] {x y : E}

/-- Lift an element of the intersection to automorphisms σ fixing x and τ
fixing y. Then στ⁻¹ belongs to the kernel and sends y to σ(y). This image
determines the common character value from σ(x/y) = x/σ(y). -/
theorem meet_bound (hz : IsPrimitiveRoot (x/y) q) (f : (orb y).Finite) :
    let χ := hz.autToPow ℚ
    Nat.card (fixImage χ x ⊓ fixImage χ y : Subgroup (ZMod q)ˣ) ≤ (fiber χ y).ncard := by
  classical
  intro χ
  let T := (fixImage χ x ⊓ fixImage χ y : Subgroup (ZMod q)ˣ)
  have reps : ∀ a : T, ∃ σ : E ≃ₐ[ℚ] E, σ x = x ∧ χ σ = a.val :=
    fun a => (mem_fixImage χ x _).mp a.property.1
  choose σ hx hc using reps
  have lives (a : T) : σ a y ∈ fiber χ y := by
    obtain ⟨τ,hy,hχ⟩ := (mem_fixImage χ y _).mp a.property.2
    have mem : σ a * τ⁻¹ ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,hc,hχ,mul_inv_cancel]
    refine ⟨⟨_,mem⟩,?_⟩
    change (σ a * τ⁻¹) y = σ a y
    have inv : τ⁻¹ y = y := by
      apply τ.injective
      rw [← AlgEquiv.mul_apply,mul_inv_cancel,hy]
      rfl
    rw [AlgEquiv.mul_apply,inv]
  let code (a : T) : fiber χ y := ⟨σ a y,lives a⟩
  have inj : Function.Injective code := by
    intro a b eq
    have e : σ a y = σ b y := congrArg Subtype.val eq
    have test : σ a (x/y) = σ b (x/y) := by
      rw [map_div₀,map_div₀,hx,hx,e]
    apply Subtype.ext
    rw [← hc,← hc]
    exact Units.ext (val_inj hz ((hz.autToPow_spec ℚ _).trans
      (test.trans (hz.autToPow_spec ℚ _).symm)))
  have fin : (fiber χ y).Finite := by
    apply f.subset
    rintro _ ⟨g,rfl⟩
    exact ⟨g.val,rfl⟩
  let _ := fin.to_subtype
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective code inj

/-- Multiplication by z=x/y transports the kernel orbit of y onto that of x. -/
theorem fiber_equal (hz : IsPrimitiveRoot (x/y) q) :
    let χ := hz.autToPow ℚ
    (fiber χ x).ncard = (fiber χ y).ncard := by
  intro χ
  have nz := hz.ne_zero (NeZero.ne q)
  have ny : y ≠ 0 := by intro h; rw [h,div_zero] at nz; contradiction
  have fixed (σ : χ.ker) : σ.val (x/y) = x/y := by
    have eq : hz.autToPow ℚ σ.val = hz.autToPow ℚ 1 :=
      (MonoidHom.mem_ker.mp σ.property).trans (map_one χ).symm
    rw [← hz.autToPow_spec ℚ σ.val,eq,hz.autToPow_spec ℚ 1]
    rfl
  have transfer (σ : χ.ker) : x/y * σ.val y = σ.val x := by
    rw [← fixed σ,← map_mul,div_mul_cancel₀ _ ny]
  have e : fiber χ x = (fun v => x/y * v) '' fiber χ y := by
    ext a
    constructor
    · rintro ⟨σ,rfl⟩
      exact ⟨σ.val y,⟨σ,rfl⟩,transfer σ⟩
    · rintro ⟨_,⟨σ,rfl⟩,rfl⟩
      exact ⟨σ,(transfer σ).symm⟩
  rw [e,Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel₀ nz h)]

#check meet_bound
#check fiber_equal
#print axioms meet_bound
#print axioms fiber_equal
end FastLaw
