import InfiniteConstants
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Constants
open Matrix

/-- Restricting scalars embeds GLₙ(L) into GL over K in dimension n [L : K]. -/
theorem restrict_gl_dim (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (n : ℕ) :
    ∃ f : GL (Fin n) L →* GL (Fin (n * Module.finrank K L)) K, Function.Injective f := by
  let V := Fin n → L
  have rank : Module.finrank K V = n * Module.finrank K L := by
    simp [V, Module.finrank_pi_fintype]
  let b : Module.Basis (Fin (n * Module.finrank K L)) K V :=
    (Module.finBasis K V).reindex (finCongr rank)
  let r : Module.End L V →* Module.End K V := {
    toFun := fun a => a.restrictScalars K
    map_one' := by ext; rfl
    map_mul' := fun a b => by ext; rfl }
  let u : LinearMap.GeneralLinearGroup L V →* LinearMap.GeneralLinearGroup K V := Units.map r
  have i : Function.Injective u := by
    intro a b h
    apply Units.ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun z : LinearMap.GeneralLinearGroup K V => z.val x) h
  let e : GL (Fin n) L ≃* LinearMap.GeneralLinearGroup L V := GeneralLinearGroup.toLin
  let e' := (GeneralLinearGroup.toLin' b).symm
  exact ⟨e'.toMonoidHom.comp (u.comp e.toMonoidHom),
    e'.injective.comp (i.comp e.injective)⟩

theorem restrict_gl (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ d : ℕ, 0 < d ∧ ∃ f : GL (Fin 2) L →* GL (Fin d) K, Function.Injective f :=
  ⟨2 * Module.finrank K L, Nat.mul_pos (by decide) (Module.finrank_pos),
    restrict_gl_dim K L 2⟩

/-- Every finitely generated subgroup of the source injects into a finitely
    generated subgroup of the target, using the images of its generators. -/
theorem local_virtual_of_embedding {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : ∀ l : List H, Group.IsVirtuallyNilpotent (WG.Hull.words l))
    (l : List G) : Group.IsVirtuallyNilpotent (WG.Hull.words l) := by
  have le : WG.Hull.words l ≤ (WG.Hull.words (l.map f)).comap f := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (show f x ∈ l.map f from List.mem_map_of_mem hx)
  let g : WG.Hull.words l →* WG.Hull.words (l.map f) := {
    toFun := fun x => ⟨f x.val,le x.property⟩
    map_one' := Subtype.ext (map_one f)
    map_mul' := fun a b => Subtype.ext (map_mul f a.val b.val) }
  exact WG.Large.virtual_sub g (fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he)))
    (h (l.map f))

/-- A counterexample to the local-to-global assertion stays a counterexample
    in the image of any faithful representation. -/
theorem transfer_failure {G J : Type} [Group G] [Group J] (g : G →* J)
    (hg : Function.Injective g)
    (h : (∀ l : List G, Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent G) :
    (∀ l : List g.range, Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent g.range := by
  let e : G ≃* g.range := MonoidHom.ofInjective hg
  exact ⟨local_virtual_of_embedding e.symm.toMonoidHom e.symm.injective h.1,
    fun v => h.2 (WG.Large.virtual_sub e.toMonoidHom e.injective v)⟩

/-- A local-to-global failure in dimension n over a finite extension L/K
    yields one in dimension n [L : K] over K. -/
theorem descend_failure (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    {n : ℕ} (H : Subgroup (GL (Fin n) L))
    (h : (∀ l : List H, Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent H) :
    ∃ J : Subgroup (GL (Fin (n * Module.finrank K L)) K),
      (∀ l : List J, Group.IsVirtuallyNilpotent (WG.Hull.words l)) ∧
      ¬ Group.IsVirtuallyNilpotent J := by
  obtain ⟨f,hf⟩ := restrict_gl_dim K L n
  exact ⟨(f.comp H.subtype).range,
    transfer_failure (f.comp H.subtype) (hf.comp H.subtype_injective) h⟩

#print axioms descend_failure
#print axioms restrict_gl_dim
#print axioms restrict_gl
#print axioms local_virtual_of_embedding
#print axioms transfer_failure
end Constants
