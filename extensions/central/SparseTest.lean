import MonoRows
import ActionProof

namespace FastLaw.TM.MonoRows
open FastLaw.Hom LocalCut Detect
variable {a r d : ℕ}

def quadratic (A : Fin a → Mat ℚ d) := Seed.probes A 1 2 (bound d 2)

theorem quad_spec (A : Fin a → Mat ℚ d) :
    Seed.Good A 1 2 (bound d 2) (quadratic A) :=
  Seed.Cap.start (fun B _ => poolSize 2 B)

theorem sparse_all (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (test : ∀ X ∈ quadratic A, Sparse (R*X*C))
    (u : List (Fin a)) : Sparse (localValue A C R u) := by
  intro i j k hx hy
  by_contra ne
  have ho := (quad_spec A).2.2 u
  rw [one_mul] at ho
  have zero := multiply (slice_entry R C i j) (slice_entry R C i k)
  apply mul_ne_zero hx hy
  apply Seed.eval_zero (B:={x | x ∈ quadratic A}) zero _ _ ho
  intro X mem
  change (R*X*C) i j * (R*X*C) i k = 0
  by_contra bad
  exact ne (test X mem i j k (left_ne_zero_of_mul bad) (right_ne_zero_of_mul bad))

theorem prune (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Rect ℚ d r) (R : Fin a → Rect ℚ r d)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    (test : ∀ i, i ∉ B → ∀ X ∈ quadratic A, Sparse (R i*X*C i)) :
    WG.Public.Free A ↔
      ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p := by
  refine ⟨fun h => ?_,retained_lift A B⟩
  rcases cut A B C R fac h with keep | ⟨i,hi,w,free⟩
  · exact keep
  exact (no_free (fun b => localValue A (C i) (R i) (w b))
    (fun b => sparse_all A _ _ (test i hi) (w b)) free).elim

#print axioms quad_spec
#print axioms sparse_all
#print axioms prune
end FastLaw.TM.MonoRows
