import WordAction

namespace InfiniteGrowth
noncomputable section
open Finsupp
open scoped Classical

variable (K : Type) [Field K]

/-- Project onto the square-free words and delete the prescribed suffix.
Right concatenation is injective, so pulling back preserves finite support. -/
def strip (w : List (Fin 4)) : Module.End K (Space K) where
  toFun x := Finsupp.comapDomain (fun t => t ++ w) (x.filter Good)
    (List.append_left_injective w).injOn
  map_add' := by
    intro x y
    ext t
    by_cases h : Good (t ++ w) <;> simp [h]
  map_smul' := by
    intro a x
    ext t
    by_cases h : Good (t ++ w) <;> simp [h]

def localFamily (i : Fin 4) : Module.End K (Space K) := strip K [i]

theorem strip_apply (w : List (Fin 4)) (x : Space K) (t : List (Fin 4)) :
    strip K w x t = if Good (t ++ w) then x (t ++ w) else 0 := rfl

theorem strip_single (w t : List (Fin 4)) (h : Good (t ++ w)) (a : K) :
    strip K w (single (t ++ w) a) = single t a := by
  ext r
  by_cases e : t = r
  · subst r
    rw [strip_apply, ite_eq_left h, single_eq_same, single_eq_same]
  · simp [strip_apply, e]

theorem strip_mul (u v : List (Fin 4)) :
    strip K u * strip K v = strip K (u ++ v) := by
  apply LinearMap.ext
  intro x
  ext t
  rw [mul_apply_eq_comp, strip_apply, strip_apply, strip_apply, ← List.append_assoc]
  by_cases h : Good (t ++ u ++ v)
  · rw [ite_eq_left h.left, ite_eq_left h]
  · rw [ite_eq_right h, ite_self]

theorem local_word_strip (w : List (Fin 4)) (hw : w ≠ []) :
    (w.map (localFamily K)).prod = strip K w := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hh : w = []
    · subst w
      simp [localFamily]
    · rw [ih hh, localFamily, strip_mul]
      rfl

theorem local_word_zero {w : List (Fin 4)} (h : ¬ Good w) :
    (w.map (localFamily K)).prod = 0 := by
  have hw : w ≠ [] := by rintro rfl; exact h good_nil
  rw [local_word_strip K w hw]
  apply LinearMap.ext
  intro x
  ext t
  have bad : ¬ Good (t ++ w) := fun hg => h hg.right
  rw [strip_apply, ite_eq_right bad]
  rfl

theorem local_word_square (w : List (Fin 4)) (hw : w ≠ []) :
    (w.map (localFamily K)).prod ^ 2 = 0 := by
  rw [sq, ← List.prod_append, ← List.map_append]
  exact local_word_zero K (fun h => h [] w [] hw (by simp))

/-- The coordinate at the empty word recovers the input at w. -/
theorem local_word_empty {w : List (Fin 4)} (h : Good w) (x : Space K) :
    (w.map (localFamily K)).prod x [] = x w := by
  by_cases hw : w = []
  · subst w
    simp
  · rw [local_word_strip K w hw, strip_apply, List.nil_append, ite_eq_left h]

theorem local_word_ne_zero {w : List (Fin 4)} (h : Good w) :
    (w.map (localFamily K)).prod ≠ 0 := by
  intro hz
  have eq := local_word_empty K h (single w 1)
  rw [hz, single_eq_same] at eq
  exact one_ne_zero eq.symm

theorem local_word_inj {u v : List (Fin 4)} (hu : Good u) (hv : Good v)
    (eq : (u.map (localFamily K)).prod = (v.map (localFamily K)).prod) : u = v := by
  have he := local_word_empty K hu (single u 1)
  rw [eq, local_word_empty K hv, single_eq_same] at he
  by_contra hn
  simp [hn] at he

/-- All products longer than the largest input word kill the given vector. -/
theorem longer_kills (x : Space K) (w : List (Fin 4))
    (hw : x.support.sup List.length < w.length) :
    (w.map (localFamily K)).prod x = 0 := by
  have hw' : w ≠ [] := by rintro rfl; simp at hw
  rw [local_word_strip K w hw']
  ext t
  have vanish : x (t ++ w) = 0 := by
    by_contra h
    have le := Finset.le_sup (f := List.length) (Finsupp.mem_support_iff.mpr h)
    rw [List.length_append] at le
    omega
  simp [strip_apply, vanish]

theorem locally_zero (x : Space K) :
    ∃ n : ℕ, ∀ w : List (Fin 4), n ≤ w.length → (w.map (localFamily K)).prod x = 0 :=
  ⟨x.support.sup List.length + 1, fun w hw => longer_kills K x w hw⟩

#check localFamily
#check locally_zero
#check local_word_inj
#print axioms strip_apply
#print axioms strip_single
#print axioms strip_mul
#print axioms local_word_strip
#print axioms local_word_zero
#print axioms local_word_square
#print axioms local_word_empty
#print axioms local_word_ne_zero
#print axioms local_word_inj
#print axioms longer_kills
#print axioms locally_zero

end
end InfiniteGrowth
