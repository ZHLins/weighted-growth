import FullLength

namespace InfiniteGrowth

/-- No nonempty block occurs twice in succession. -/
def Good (w : List (Fin 4)) : Prop :=
  ∀ a x b : List (Fin 4), x ≠ [] → w ≠ a ++ x ++ x ++ b

theorem good_nil : Good [] := by
  intro a x b hx e
  simp [hx] at e

theorem Good.left {u v : List (Fin 4)} (h : Good (u ++ v)) : Good u := by
  intro a x b hx e
  exact h a x (b ++ v) hx (by simp [e])

theorem Good.right {u v : List (Fin 4)} (h : Good (u ++ v)) : Good v := by
  intro a x b hx e
  exact h (u ++ a) x b hx (by simp [e])

theorem Good.factor {a x b : List (Fin 4)} (h : Good (a ++ x ++ b)) : Good x :=
  h.left.right

#check Good.factor
#print axioms good_nil
#print axioms Good.left
#print axioms Good.right
#print axioms Good.factor
end InfiniteGrowth
