import FieldBoundary
import Mathlib.FieldTheory.AlgebraicClosure

/- If the relative algebraic closure of a finite field in K is infinite,
   the obstruction already occurs in a subgroup of GL₂(K). -/
namespace Constants
open Matrix

/-- Any finitely generated matrix group over an algebraic extension of a finite
    field is finite. The proof uses a single finite extension containing all
    entries of both the generators and their inverses. -/
theorem finite_words_over_algebraic (F : Type) [Field F] [Finite F]
    {L : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    {d : ℕ} (l : List (GL (Fin d) L)) : Finite (WG.Hull.words l) := by
  classical
  let e (g : GL (Fin d) L) (p : Fin d × Fin d) := g.val p.1 p.2
  let S : Set L := ⋃ g ∈ {g | g ∈ l}, Set.range (e g) ∪ Set.range (e g⁻¹)
  have hs : S.Finite := l.finite_toSet.biUnion (fun g _ =>
    (Set.finite_range (e g)).union (Set.finite_range (e g⁻¹)))
  let : Finite S := hs
  let T := IntermediateField.adjoin F S
  have : FiniteDimensional F T := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  have : Finite T := Module.finite_of_finite F
  let P (x : GL (Fin d) L) := ∀ i j, x.val i j ∈ T
  have one : P 1 := by
    intro i j
    change (1 : Matrix (Fin d) (Fin d) L) i j ∈ T
    rw [Matrix.one_apply]
    split <;> simp
  have mult (x y : GL (Fin d) L) (hx : P x) (hy : P y) : P (x*y) := by
    intro i j
    rw [Units.val_mul, Matrix.mul_apply]
    exact T.sum_mem (fun _ _ => T.mul_mem (hx _ _) (hy _ _))
  have inside (x : GL (Fin d) L) (hx : x ∈ WG.Hull.words l) : P x ∧ P x⁻¹ := by
    refine Subgroup.closure_induction (p := fun y _ => P y ∧ P y⁻¹) ?_ ?_ ?_ ?_ hx
    · intro g hg
      constructor
      · intro i j
        exact IntermediateField.subset_adjoin F S (Set.mem_iUnion₂.mpr
          ⟨g,hg,Or.inl ⟨(i,j),rfl⟩⟩)
      · intro i j
        exact IntermediateField.subset_adjoin F S (Set.mem_iUnion₂.mpr
          ⟨g,hg,Or.inr ⟨(i,j),rfl⟩⟩)
    · exact ⟨one,by simpa⟩
    · intro a b _ _ ha hb
      exact ⟨mult a b ha.1 hb.1,by rw [_root_.mul_inv_rev]; exact mult _ _ hb.2 ha.2⟩
    · intro a _ ha
      exact ⟨ha.2,by rw [inv_inv]; exact ha.1⟩
  let fn (x : WG.Hull.words l) (i j : Fin d) : T :=
    ⟨x.val.val i j,(inside x.val x.property).1 i j⟩
  refine Finite.of_injective fn ?_
  intro x y h
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact congrArg (fun v : T => v.val) (congrFun (congrFun h i) j)

/-- Local finiteness passes to a group admitting an injective homomorphism. -/
theorem finite_words_of_embedding {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : ∀ l : List H, Finite (WG.Hull.words l))
    (l : List G) : Finite (WG.Hull.words l) := by
  have le : WG.Hull.words l ≤ (WG.Hull.words (l.map f)).comap f := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (show f x ∈ l.map f from List.mem_map_of_mem hx)
  let g (x : WG.Hull.words l) : WG.Hull.words (l.map f) := ⟨f x.val,le x.property⟩
  have := h (l.map f)
  exact Finite.of_injective g (fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he)))

/-- An infinite constant field produces a locally finite subgroup of GL₂(K)
    that is not virtually nilpotent. No finite generation of K is assumed. -/
theorem infinite_constants {F K : Type} [Field F] [Finite F] [Field K] [Algebra F K]
    (h : Set.Infinite {x : K | IsAlgebraic F x}) :
    ∃ H : Subgroup (GL (Fin 2) K), (∀ l : List H, Finite (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent H := by
  let C := algebraicClosure F K
  have hc : (C : Set K).Infinite := h.mono (fun _ hx => mem_algebraicClosure_iff.mpr hx)
  let : Infinite C := hc.to_subtype
  let f : GL (Fin 2) C →* GL (Fin 2) K := GeneralLinearGroup.map (algebraMap C K)
  have inj : Function.Injective f := by
    intro x y e
    apply Units.ext
    ext i j
    exact congrArg (fun g : GL (Fin 2) K => g.val i j) e
  let e : GL (Fin 2) C ≃* f.range := MonoidHom.ofInjective inj
  refine ⟨f.range,finite_words_of_embedding e.symm.toMonoidHom e.symm.injective
    (finite_words_over_algebraic F),?_⟩
  exact fun virt => FieldBoundary.nonvirtual C
    (WG.Large.virtual_sub e.toMonoidHom e.injective virt)

#print axioms finite_words_over_algebraic
#print axioms finite_words_of_embedding
#print axioms infinite_constants
end Constants
