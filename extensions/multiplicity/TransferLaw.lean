import FullLength

namespace LawBound
open Constants

variable {F K : Type} [Field F] [Field K] {r d s : ℕ} {ι : Type*} {u v : List ι}

/-- An injective matrix monoid map preserves the cardinality of every
positive word ball, including those of a singular generating family. -/
theorem subexp_embedding (f : Square F r →* Square K d) (hf : Function.Injective f)
    (A : Fin s → Square F r) :
    WG.Journal.Subexp (f ∘ A) ↔ WG.Journal.Subexp A := by
  have eq (n : ℕ) :
      (WG.Public.ball (f ∘ A) n).ncard = (WG.Public.ball A n).ncard := by
    rw [← WG.Public.imageBall (f ∘ A) A f (map_mul f) (fun _ => rfl) n,
      Set.ncard_image_of_injective _ hf]
  simp only [WG.Journal.Subexp, eq]

/-- Pull back the common-law quantifiers, including all substitutions
in the generated semigroup and words over any alphabet. -/
theorem common_embedded (f : Square F r →* Square K d) (hf : Function.Injective f)
    (law : Common K d u v) : Common F r u v := by
  intro s hs A slow p hp
  have mem {x : Square F r} (hx : x ∈ Subsemigroup.closure (Set.range A)) :
      f x ∈ Subsemigroup.closure (Set.range (f ∘ A)) := by
    induction hx using Subsemigroup.closure_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact Subsemigroup.subset_closure ⟨i,rfl⟩
    | mul _ _ _ _ h k =>
      rw [map_mul]
      exact Subsemigroup.mul_mem _ h k
  apply hf
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  exact law s hs (f ∘ A) ((subexp_embedding f hf A).mpr slow)
    (f ∘ p) (fun i => mem (hp i))

/-- Any embedding of fields induces a restriction of common positive laws. -/
theorem common_pullback (i : F →+* K) (law : Common K d u v) : Common F d u v := by
  let f : Square F d →* Square K d := i.mapMatrix.toMonoidHom
  have hf : Function.Injective f := Matrix.map_injective i.injective
  exact common_embedded f hf law

theorem common_rat [CharZero K] (law : Common K d u v) :
    Common ℚ d u v :=
  common_pullback (Rat.castHom K) law

#check common_pullback
#check common_rat
#print axioms subexp_embedding
#print axioms common_embedded
#print axioms common_pullback
#print axioms common_rat

end LawBound
