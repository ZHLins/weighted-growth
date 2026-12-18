import Further
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.ZMod.Basic

/- A group of binary lamps with translations by a binary vector space.
   No restriction on the support of a lamp configuration is needed. -/
namespace Lamp
noncomputable section
open Multiplicative SemidirectProduct

abbrev H := ℕ → ZMod 2
abbrev F := H → ZMod 2

theorem bit_twice (a : ZMod 2) : a+a = 0 := by
  rw [← two_mul,show (2 : ZMod 2) = 0 from by decide,zero_mul]

theorem twice (t : H) : t+t = 0 := funext fun i => bit_twice (t i)

theorem twice_lamps (f : F) : f+f = 0 := funext fun x => bit_twice (f x)

def act : Multiplicative H →* MulAut (Multiplicative F) where
  toFun t := {
    toFun := fun f => ofAdd (fun x => f.toAdd (x+t.toAdd))
    invFun := fun f => ofAdd (fun x => f.toAdd (x+t.toAdd))
    left_inv := fun f => by
      apply Multiplicative.toAdd.injective
      funext x
      change f.toAdd (x+t.toAdd+t.toAdd) = _
      rw [add_assoc,twice,add_zero]
    right_inv := fun f => by
      apply Multiplicative.toAdd.injective
      funext x
      change f.toAdd (x+t.toAdd+t.toAdd) = _
      rw [add_assoc,twice,add_zero]
    map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    funext x
    change f.toAdd (x+0) = f.toAdd x
    rw [add_zero]
  map_mul' := by
    intro t s
    apply MulEquiv.ext
    intro f
    apply Multiplicative.toAdd.injective
    funext x
    change f.toAdd (x+(t.toAdd+s.toAdd)) = f.toAdd (x+t.toAdd+s.toAdd)
    rw [add_assoc]

abbrev G := SemidirectProduct (Multiplicative F) (Multiplicative H) act

def lamps (f : F) : G := inl (ofAdd f)
def move (t : H) : G := inr (ofAdd t)

theorem lamps_injective : Function.Injective lamps :=
  inl_injective.comp Multiplicative.ofAdd.injective

theorem lamps_add (f g : F) : lamps f * lamps g = lamps (f+g) :=
  (map_mul inl (ofAdd f) (ofAdd g)).symm

theorem lamps_zero : lamps 0 = 1 := rfl

theorem move_add (s t : H) : move s * move t = move (s+t) :=
  (map_mul inr (ofAdd s) (ofAdd t)).symm

theorem move_zero : move 0 = 1 := rfl

/-- Conjugation translates the lamps. -/
theorem shift (t : H) (f : F) :
    move t * lamps f * move t = lamps (fun x => f (x+t)) := by
  have h : (ofAdd t)⁻¹ = ofAdd t :=
    inv_eq_of_mul_eq_one_right (congrArg ofAdd (twice t))
  have e := inl_aut (φ := act) (ofAdd t) (ofAdd f)
  rw [h] at e
  exact e.symm

#check lamps_add
#check move_add
#check shift
#print axioms lamps_add
#print axioms lamps_injective
#print axioms shift
end
end Lamp
