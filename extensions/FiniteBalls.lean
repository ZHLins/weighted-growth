import LocalCriterion
import AffineSeparation
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/- A finite list of words can be separated at once by two invertible
   generators of a semigroup of subexponential growth. -/
namespace Constants
open Matrix WG.Hull
noncomputable section
variable {K L : Type} [Field K] [Field L] {d n : ℕ}

abbrev Square (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

theorem pad (K : Type) [Field K] {n d : ℕ} (le : n ≤ d) :
    ∃ f : Square K n →* Square K d, Function.Injective f := by
  let k := d - n
  let g : Square K n →* Matrix (Fin n ⊕ Fin k) (Fin n ⊕ Fin k) K := {
    toFun := fun M => fromBlocks M 0 0 (1 : Square K k)
    map_one' := fromBlocks_one
    map_mul' := fun M N => by simp [fromBlocks_multiply] }
  have i : Function.Injective g := by
    intro X Y eq
    exact (fromBlocks_inj.mp eq).1
  let e : Fin n ⊕ Fin k ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le le))
  let b := reindexAlgEquiv K K e
  exact ⟨b.toMonoidHom.comp g,b.injective.comp i⟩

theorem local_affine (l : List (affineTorsion L)) :
    Group.IsVirtuallyNilpotent (words l) := by
  obtain ⟨A,ha,hi⟩ := locally_abelian l
  exact ⟨A, inferInstance, hi⟩

def two {M : Type} (p : Bool → M) (i : Fin 2) : M := p (decide (i = 1))

theorem image_slow {s : ℕ} (hs : 0 < s) (hd : 0 < d)
    (f : affineTorsion L →* Square K d) (a : Fin s → affineTorsion L) :
    WG.Journal.Subexp (f ∘ a) := by
  apply ((WG.Journal.real_ball_iff _).trans (WG.Public.matrix _ hd hs).1).mpr
  rintro ⟨p,mem,inj⟩
  have lift (i : Bool) : ∃ x, f x = p i := by
    let R : Subsemigroup (Square K d) := {
      carrier := Set.range f
      mul_mem' := by
        rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
        exact ⟨x*y,map_mul f x y⟩ }
    have le : Subsemigroup.closure (Set.range (f ∘ a)) ≤ R := by
      apply Subsemigroup.closure_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨a j,rfl⟩
    exact le (mem i)
  choose q eq using lift
  apply no_pair_of_local (affineTorsion L) local_affine
  refine ⟨(affineTorsion L).subtype ∘ q,fun i => (q i).property,?_⟩
  intro u v hu hv he
  have e : (u.map q).prod = (v.map q).prod := by
    apply (affineTorsion L).subtype_injective
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact he
  have e' := congrArg f e
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map,
    (show f ∘ q = p from funext eq)] at e'
  exact inj u v hu hv e'

def FreeOn (K : Type) [Field K] (d : ℕ) (S : Set (List Bool)) : Prop :=
  ∃ p : Bool → Square K d, (∀ i, IsUnit (p i)) ∧ WG.Journal.Subexp (two p) ∧
    Set.InjOn (fun w => (w.map p).prod) S

theorem finite_balls (hd : 0 < d) (le : n ≤ d)
    (h : Set.Infinite {x : L | IsOfFinOrder x})
    (f : affineTorsion L →* Square K n) (hf : Function.Injective f)
    {S : Set (List Bool)} (hs : S.Finite) : FreeOn K d S := by
  obtain ⟨g,hg⟩ := pad K le
  let r := g.comp f
  obtain ⟨q,inj⟩ := finite_separation h hs
  refine ⟨r ∘ q,fun i => (Group.isUnit (q i)).map r,
    image_slow (by decide) hd r (two q),?_⟩
  intro u hu v hv eq
  apply inj hu hv
  apply hg.comp hf
  change r (u.map q).prod = r (v.map q).prod
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  exact eq

universe v
/-- The same variable and substitution convention as WG.Short.Universal. -/
def Common (K : Type) [Field K] (d : ℕ) {ι : Type v} (u v : List ι) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ A : Fin s → Square K d, WG.Journal.Subexp A →
  ∀ p : ι → Square K d, (∀ i, p i ∈ Subsemigroup.closure (Set.range A)) →
    (u.map p).prod = (v.map p).prod

theorem trivial_of_free_on (balls : ∀ S : Set (List Bool), S.Finite → FreeOn K d S)
    {ι : Type v} {u v : List ι} (law : Common K d u v) : u = v := by
  apply WG.Short.binary_maps
  intro h
  obtain ⟨p,_,slow,inj⟩ := balls {u.map h,v.map h} (by simp)
  have mem (i : ι) : (p ∘ h) i ∈ Subsemigroup.closure (Set.range (two p)) := by
    apply Subsemigroup.subset_closure
    change ∃ j, two p j = p (h i)
    cases h i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  apply inj (show u.map h ∈ ({u.map h,v.map h} : Set _) by simp)
    (show v.map h ∈ ({u.map h,v.map h} : Set _) by simp)
  dsimp only
  rw [List.map_map,List.map_map]
  exact law 2 (by decide) _ slow _ mem

theorem infinite_roots_no_law (h : Set.Infinite {x : K | IsOfFinOrder x}) (hd : 2 ≤ d)
    {ι : Type v} {u v : List ι} (law : Common K d u v) : u = v :=
  trivial_of_free_on (fun _ hs => finite_balls (by omega) hd h
    ((Units.coeHom _).comp (affineTorsion K).subtype)
    (Units.val_injective.comp (affineTorsion K).subtype_injective) hs) law

#print Common
#print FreeOn
#check finite_balls
#print axioms pad
#print axioms image_slow
#print axioms finite_balls
#print axioms trivial_of_free_on
#print axioms infinite_roots_no_law
end
end Constants
