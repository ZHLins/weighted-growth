import LampGroup
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Finiteness.Cardinality

namespace Lamp
open Multiplicative SemidirectProduct

/-- The square has no translation part. Every pure lamp has square one. -/
theorem fourth (g : G) : g^4 = 1 := by
  have right : (g*g).right = 1 := congrArg ofAdd (twice g.right.toAdd)
  rw [show 4 = 2*2 by decide,pow_mul,pow_two,pow_two]
  apply SemidirectProduct.ext
  · rw [mul_left,right,map_one,MulAut.one_apply]
    exact congrArg ofAdd (twice_lamps (g*g).left.toAdd)
  · rw [mul_right,right,one_mul,one_right]

theorem two_group : IsPGroup 2 G := fun g => ⟨2,fourth g⟩

/-- All translations lie in a finite binary span T. The lamp part lies
    in the span L of the translates by T of the original lamp parts. -/
theorem local_finite (S : Set G) (hs : S.Finite) : Finite (Subgroup.closure S) := by
  let := hs.to_subtype
  let t : S → H := fun g => g.val.right.toAdd
  let T := Submodule.span (ZMod 2) (Set.range t)
  have : Module.Finite (ZMod 2) T := Module.Finite.span_of_finite _ (Set.finite_range t)
  have : Finite T := Module.finite_of_finite (ZMod 2)
  let l : S × T → F := fun p x => p.1.val.left.toAdd (x+p.2.val)
  let L := Submodule.span (ZMod 2) (Set.range l)
  have : Module.Finite (ZMod 2) L := Module.Finite.span_of_finite _ (Set.finite_range l)
  have : Finite L := Module.finite_of_finite (ZMod 2)
  let P := fun g : G => g.right.toAdd ∈ T ∧
    ∀ s ∈ T, (fun x => g.left.toAdd (x+s)) ∈ L
  have mul {g h : G} (hg : P g) (hh : P h) : P (g*h) := by
    refine ⟨T.add_mem hg.1 hh.1, fun s hs => ?_⟩
    have a := L.add_mem (hg.2 s hs) (hh.2 (s+g.right.toAdd) (T.add_mem hs hg.1))
    have eq : (fun x => (g*h).left.toAdd (x+s)) =
        (fun x => g.left.toAdd (x+s)) + (fun x => h.left.toAdd (x+(s+g.right.toAdd))) := by
      funext x
      change g.left.toAdd (x+s) + h.left.toAdd (x+s+g.right.toAdd) = _
      rw [add_assoc]
      rfl
    rw [eq]
    exact a
  have all (g : G) (hg : g ∈ Subgroup.closure S) : P g := by
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      exact ⟨Submodule.subset_span ⟨⟨g,h⟩,rfl⟩,
        fun s hs => Submodule.subset_span ⟨(⟨g,h⟩,⟨s,hs⟩),rfl⟩⟩
    | one => exact ⟨T.zero_mem,fun _ _ => L.zero_mem⟩
    | mul _ _ _ _ hg hh => exact mul hg hh
    | inv g _ h =>
      have eq : g⁻¹ = g*g*g := inv_eq_of_mul_eq_one_right (by
        simpa only [pow_succ',pow_zero,mul_one,mul_assoc] using fourth g)
      rw [eq]
      exact mul (mul h h) h
  have left (g : Subgroup.closure S) : g.val.left.toAdd ∈ L := by
    simpa only [add_zero] using (all g.val g.property).2 0 T.zero_mem
  let code : Subgroup.closure S → L × T := fun g =>
    (⟨_,left g⟩,⟨_,(all g.val g.property).1⟩)
  apply Finite.of_injective code
  intro g h e
  apply Subtype.ext
  apply SemidirectProduct.ext
  · exact Multiplicative.toAdd.injective (congrArg (fun p : L × T => p.1.val) e)
  · exact Multiplicative.toAdd.injective (congrArg (fun p : L × T => p.2.val) e)

theorem local_two (S : Set G) (hs : S.Finite) :
    ∃ k : ℕ, Nat.card (Subgroup.closure S) = 2^k := by
  have := local_finite S hs
  exact IsPGroup.iff_card.mp (two_group.to_subgroup _)

#check fourth
#check two_group
#check local_finite
#check local_two
#print axioms fourth
#print axioms two_group
#print axioms local_finite
#print axioms local_two
end Lamp
