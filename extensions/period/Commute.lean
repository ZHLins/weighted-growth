import OrbitMeet
namespace FastLaw

variable {q : ℕ} [NeZero q] {E : Type} [Field E] [Algebra ℚ E] {x y : E}

theorem commute_hit (hz : IsPrimitiveRoot (x/y) q)
    {a b : (ZMod q)ˣ} (ha : a ∈ fixImage (hz.autToPow ℚ) x)
    (hb : b ∈ fixImage (hz.autToPow ℚ) y) :
    y * valZ (x/y) (((a : ZMod q)-1)*((b : ZMod q)-1)) ∈ fiber (hz.autToPow ℚ) y := by
  obtain ⟨σ,hσ,ea⟩ := (mem_fixImage _ _ _).mp ha
  obtain ⟨τ,hτ,eb⟩ := (mem_fixImage _ _ _).mp hb
  let χ := hz.autToPow ℚ
  let z := x/y
  have nz : z ≠ 0 := hz.ne_zero (NeZero.ne q)
  have ny : y ≠ 0 := by
    intro he
    exact nz (by simp [z,he])
  have xy : x = y*z := by unfold z; field_simp
  let g := σ*τ*σ⁻¹*τ⁻¹
  have hg : χ g = 1 := by
    simp only [g,map_mul,map_inv]
    rw [mul_comm (χ σ),mul_assoc (χ τ) (χ σ),mul_inv_cancel,mul_one,mul_inv_cancel]
  refine ⟨⟨g,hg⟩,?_⟩
  change g y = y * _
  have ses : σ⁻¹ y = x / σ⁻¹ z := by
    rw [← show σ⁻¹ x = x from (congrArg (fun e => σ⁻¹ e) hσ).symm.trans (σ.symm_apply_apply _),
       ← map_div₀]
    congr 1
    rw [xy]
    field_simp
  have c : (σ*τ*σ⁻¹) z = τ z := by
    have e : χ (σ*τ*σ⁻¹) = χ τ := by
      rw [map_mul,map_inv,map_mul,mul_comm (χ σ),mul_assoc,mul_inv_cancel,mul_one]
    exact (hz.autToPow_spec ℚ _).symm.trans
      ((congrArg (fun u : (ZMod q)ˣ => valZ z (u : ZMod q)) e).trans (hz.autToPow_spec ℚ _))
  have ty : τ⁻¹ y = y := by
    exact (congrArg (fun e => τ⁻¹ e) hτ).symm.trans (τ.symm_apply_apply _)
  have sy : σ y * σ z = y*z := by rw [← map_mul,← xy,hσ]
  have u : valZ z (a : ZMod q) = σ z := by rw [← ea]; exact hz.autToPow_spec ℚ σ
  have v : valZ z (b : ZMod q) = τ z := by rw [← eb]; exact hz.autToPow_spec ℚ τ
  have w : valZ z ((a : ZMod q)*(b : ZMod q)) = σ (τ z) := by
    rw [← v, map_val hz,ea]
  have one : valZ z (1 : ZMod q) = z := by simpa using val_coe hz 1
  rw [show ((a:ZMod q)-1)*((b : ZMod q)-1) = ((a:ZMod q)*(b : ZMod q) + 1) - ((a:ZMod q)+(b:ZMod q)) by ring,
      val_sub hz,val_add hz,val_add hz,u,v,w,one]
  rw [show g y = (σ*τ) (σ⁻¹ y) by simp only [g,AlgEquiv.mul_apply,ty],
      ses,map_div₀,← AlgEquiv.mul_apply,c,AlgEquiv.mul_apply,
      show τ x = y * τ z by rw [xy,map_mul,hτ],map_mul]
  have nsz : σ z ≠ 0 := (map_ne_zero σ).mpr nz
  have ntz : τ z ≠ 0 := (map_ne_zero τ).mpr nz
  field_simp
  grind

theorem charge (hz : IsPrimitiveRoot (x/y) q) (fy : (orb y).Finite)
    (S : Set (ZMod q))
    (hit : ∀ j ∈ S, y * valZ (x/y) j ∈ fiber (hz.autToPow ℚ) y) :
    S.ncard ≤ (fiber (hz.autToPow ℚ) y).ncard := by
  have ny : y ≠ 0 := by
    intro he
    exact hz.ne_zero (NeZero.ne q) (by simp [he])
  refine Set.ncard_le_ncard_of_injOn (fun j => y * valZ (x/y) j) hit ?_ ?_
  · exact fun i _ j _ eq => val_inj hz (mul_left_cancel₀ ny eq)
  · exact fy.subset (by rintro _ ⟨g,rfl⟩; exact ⟨g.val,rfl⟩)

#print axioms commute_hit
#print axioms charge
end FastLaw
