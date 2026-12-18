import ShortPower

namespace FastLaw

variable {E : Type} [Field E] [Algebra ℚ E]
variable {H : Type} [CommGroup H]

def orb (x : E) := Set.range (fun g : E ≃ₐ[ℚ] E => g x)

variable (χ : (E ≃ₐ[ℚ] E) →* H)

def fiber (x : E) := Set.range (fun g : χ.ker => g.val x)

def fixImage (x : E) : Subgroup H where
  carrier := {a | ∃ g : E ≃ₐ[ℚ] E, g x = x ∧ χ g = a}
  one_mem' := ⟨1,rfl,map_one χ⟩
  mul_mem' := by
    rintro _ _ ⟨g,hg,rfl⟩ ⟨k,hk,rfl⟩
    exact ⟨g*k,by rw [AlgEquiv.mul_apply,hk,hg],map_mul χ _ _⟩
  inv_mem' := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨g⁻¹,?_,map_inv χ _⟩
    apply g.injective
    rw [← AlgEquiv.mul_apply,mul_inv_cancel,hg]
    rfl

theorem mem_fixImage (x : E) (a : H) :
    a ∈ fixImage χ x ↔ ∃ g : E ≃ₐ[ℚ] E, g x = x ∧ χ g = a := Iff.rfl

theorem same_image {x y : E} (h : ¬ Disjoint (orb x) (orb y)) :
    fixImage χ x = fixImage χ y := by
  have mono {u v : E} (t : E ≃ₐ[ℚ] E) (ht : t u = v) : fixImage χ u ≤ fixImage χ v := by
    rintro _ ⟨g,hg,rfl⟩
    refine ⟨t*g*t⁻¹,?_,?_⟩
    · subst v
      rw [AlgEquiv.mul_apply,← AlgEquiv.mul_apply t⁻¹ t,inv_mul_cancel]
      change (t*g) u = t u
      rw [AlgEquiv.mul_apply,hg]
    · rw [map_mul,map_mul,map_inv,mul_comm (χ t) (χ g),mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨z,⟨g,hg⟩,⟨k,hk⟩⟩ := Set.not_disjoint_iff_nonempty_inter.mp h
  change g x = z at hg
  change k y = z at hk
  apply le_antisymm
  · apply mono (k⁻¹*g)
    rw [AlgEquiv.mul_apply,hg,← hk,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl
  · apply mono (g⁻¹*k)
    rw [AlgEquiv.mul_apply,hk,← hg,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl

/-- The two ways of counting a point of the orbit and an automorphism
image over it. The full automorphism group need not be finite. -/
theorem orbit_card (sur : Function.Surjective χ) (x : E) :
    (orb x).ncard * Nat.card (fixImage χ x) = Nat.card H * (fiber χ x).ncard := by
  classical
  let G := E ≃ₐ[ℚ] E
  choose lift hlift using sur
  have reps : ∀ a : orb x, ∃ g : G, g x = a.val := fun a => a.property
  choose pick hpick using reps
  let tag := fun a : orb x => fun b : fixImage χ x => χ (pick a) * b.val
  have lives (a : orb x) (b : fixImage χ x) : (lift (tag a b))⁻¹ a.val ∈ fiber χ x := by
    obtain ⟨k,hk,eq⟩ := (mem_fixImage χ x b.val).mp b.property
    have mem : (lift (tag a b))⁻¹ * (pick a * k) ∈ χ.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,map_mul,hlift,eq]
      exact inv_mul_cancel _
    refine ⟨⟨_,mem⟩,?_⟩
    change ((lift (tag a b))⁻¹ * (pick a * k)) x = _
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hk,hpick]
  let f : orb x × fixImage χ x → H × fiber χ x := fun p =>
    (tag p.1 p.2,⟨(lift (tag p.1 p.2))⁻¹ p.1.val,lives _ _⟩)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have tg : tag a b = tag c d := congrArg Prod.fst eq
    have point : (lift (tag a b))⁻¹ a.val = (lift (tag c d))⁻¹ c.val :=
      congrArg (fun u : H × fiber χ x => u.2.val) eq
    rw [tg] at point
    have ac : a = c := Subtype.ext ((lift (tag c d))⁻¹.injective point)
    subst c
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show χ (pick a) * b.val = χ (pick a) * d.val from tg)))
  have onto : Function.Surjective f := by
    rintro ⟨h,z⟩
    obtain ⟨g,hg⟩ := z.property
    change g.val x = z.val at hg
    let a : orb x := ⟨lift h z.val,⟨lift h * g.val,congrArg (lift h) hg⟩⟩
    have mem : (χ (pick a))⁻¹ * h ∈ fixImage χ x := by
      refine ⟨(pick a)⁻¹ * (lift h * g.val),?_,?_⟩
      · rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hg]
        change (pick a)⁻¹ a.val = x
        rw [← hpick a,← AlgEquiv.mul_apply,inv_mul_cancel]
        rfl
      · rw [map_mul,map_inv,map_mul,hlift,MonoidHom.mem_ker.mp g.property,mul_one]
    let b : fixImage χ x := ⟨_,mem⟩
    have tg : tag a b = h := mul_inv_cancel_left _ _
    refine ⟨(a,b),Prod.ext tg (Subtype.ext ?_)⟩
    change (lift (tag a b))⁻¹ (lift h z.val) = z.val
    rw [tg,← AlgEquiv.mul_apply,inv_mul_cancel]
    rfl
  have card := Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  rw [Nat.card_prod,Nat.card_prod] at card
  simpa only [Nat.card_coe_set_eq] using card

#check mem_fixImage
#check same_image
#check orbit_card
#print axioms mem_fixImage
#print axioms same_image
#print axioms orbit_card
end FastLaw
