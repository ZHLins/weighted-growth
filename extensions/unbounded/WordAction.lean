import GoodWords
import Mathlib.LinearAlgebra.Finsupp.LSum

namespace InfiniteGrowth
noncomputable section
open Finsupp
open scoped Classical

/-- The algebraic direct sum with basis indexed by finite words. -/
abbrev Space (K : Type) [Zero K] := List (Fin 4) →₀ K

variable (K : Type) [Field K]

/-- Prefix a word, killing the column if the result contains a square. -/
def prepend (w : List (Fin 4)) : Module.End K (Space K) :=
  Finsupp.lift (Space K) K (List (Fin 4)) fun v =>
    if Good (w ++ v) then single (w ++ v) 1 else 0

def family (i : Fin 4) : Module.End K (Space K) := prepend K [i]

/-- Each column is either zero or a single basis vector when r = 1. -/
theorem prepend_single (w v : List (Fin 4)) (r : K) :
    prepend K w (single v r) = if Good (w ++ v) then single (w ++ v) r else 0 := by
  by_cases h : Good (w ++ v) <;> simp [prepend, h, smul_single]

theorem prepend_mul (u v : List (Fin 4)) :
    prepend K u * prepend K v = prepend K (u ++ v) := by
  apply Finsupp.lhom_ext
  intro x r
  rw [mul_apply_eq_comp, prepend_single, prepend_single, List.append_assoc]
  by_cases h : Good (v ++ x)
  · rw [ite_eq_left h, prepend_single]
  · have bad : ¬ Good (u ++ (v ++ x)) := fun hg => h hg.right
    rw [ite_eq_right h, ite_eq_right bad, map_zero]

/-- Restrict to nonempty products because prefixing the empty word
projects onto the square-free basis vectors. -/
theorem word_prepend (w : List (Fin 4)) (hw : w ≠ []) :
    (w.map (family K)).prod = prepend K w := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hh : w = []
    · subst w
      simp [family]
    · rw [ih hh, family, prepend_mul]
      rfl

theorem word_zero {w : List (Fin 4)} (h : ¬ Good w) :
    (w.map (family K)).prod = 0 := by
  have hw : w ≠ [] := by rintro rfl; exact h good_nil
  rw [word_prepend K w hw]
  apply Finsupp.lhom_ext
  intro v r
  have bad : ¬ Good (w ++ v) := fun hg => h hg.left
  rw [prepend_single, ite_eq_right bad]
  rfl

theorem word_square (w : List (Fin 4)) (hw : w ≠ []) :
    (w.map (family K)).prod ^ 2 = 0 := by
  rw [sq, ← List.prod_append, ← List.map_append]
  exact word_zero K (fun h => h [] w [] hw (by simp))

/-- A single input vector distinguishes all square-free words. -/
theorem word_empty {w : List (Fin 4)} (h : Good w) :
    (w.map (family K)).prod (single [] 1) = single w 1 := by
  by_cases hw : w = []
  · subst w
    simp
  · rw [word_prepend K w hw, prepend_single, List.append_nil, ite_eq_left h]

theorem word_ne_zero {w : List (Fin 4)} (h : Good w) :
    (w.map (family K)).prod ≠ 0 := by
  intro hz
  have eq := word_empty K h
  rw [hz] at eq
  exact (Finsupp.single_ne_zero.mpr one_ne_zero) eq.symm

theorem word_inj {u v : List (Fin 4)} (hu : Good u) (hv : Good v)
    (eq : (u.map (family K)).prod = (v.map (family K)).prod) : u = v := by
  have he := word_empty K hu
  rw [eq, word_empty K hv] at he
  exact Finsupp.single_left_injective (one_ne_zero : (1 : K) ≠ 0) he.symm

#check family
#check word_square
#check word_inj
#print axioms prepend_single
#print axioms prepend_mul
#print axioms word_prepend
#print axioms word_zero
#print axioms word_square
#print axioms word_empty
#print axioms word_ne_zero
#print axioms word_inj

end
end InfiniteGrowth
