import SeedTest

namespace FastLaw.TM.Seed
open FastLaw.Hom FastLaw.TM.LocalCut
variable {d a k : ℕ} {A : Fin a → Mat ℚ d}

def linearTable (A : Fin a → Mat ℚ d) :=
  probes A 1 1 (bound d 1)

theorem linear_spec (A : Fin a → Mat ℚ d) :
    Good A 1 1 (bound d 1) (linearTable A) :=
  Cap.start (fun B _ => poolSize 1 B)

theorem commute_all (R : Matrix (Fin k) (Fin d) ℚ) (C : Matrix (Fin d) (Fin k) ℚ)
    (test : ∀ X ∈ linearTable A, ∀ Y ∈ linearTable A,
      (R*X*C)*(R*Y*C) = (R*Y*C)*(R*X*C))
    (u v : List (Fin a)) :
    (R*(u.map A).prod*C)*(R*(v.map A).prod*C) =
      (R*(v.map A).prod*C)*(R*(u.map A).prod*C) := by
  have go (D : Mat ℚ k)
      (good : ∀ X ∈ linearTable A, (R*X*C)*D = D*(R*X*C))
      (w : List (Fin a)) : (R*(w.map A).prod*C)*D = D*(R*(w.map A).prod*C) := by
    have c : ∀ i j, (fun _ : Mat ℚ d => D i j) ∈ space ℚ d 0 := fun i j => constant _
    ext i j
    have left := wide_mul (f:=fun X => R*X*C) (g:=fun _ => D) (slice_entry R C) c i j
    have right := wide_mul (f:=fun _ => D) (g:=fun X => R*X*C) c (slice_entry R C) i j
    have vanish := (space ℚ d 1).sub_mem left right
    apply sub_eq_zero.mp
    have hw := (linear_spec A).2.2 w
    rw [one_mul] at hw
    exact eval_zero (B:={x | x ∈ linearTable A}) vanish (by intro X hx; simp [good X hx]) _ hw
  exact go _ (fun X hx => (go _ (fun Y hy => (test X hx Y hy).symm) v).symm) u

/-- Deleting commuting local semigroups does not require a rank bound.
The remaining free-pair test may be repeated on a smaller alphabet. -/
theorem prune (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin k) ℚ) (R : Fin a → Matrix (Fin k) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    (test : ∀ i, i ∉ B → ∀ X ∈ linearTable A, ∀ Y ∈ linearTable A,
      (R i*X*C i)*(R i*Y*C i) = (R i*Y*C i)*(R i*X*C i)) :
    WG.Public.Free A ↔
      ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p := by
  refine ⟨fun h => ?_,retained_lift A B⟩
  rcases cut_strong A B C R fac h with keep | ⟨i,hi,w,_,inj⟩
  · exact keep
  have bad : [false,true] = [true,false] := inj (by
    simpa using commute_all (R i) (C i) (test i hi) (w false) (w true))
  simp at bad

#print axioms linear_spec
#print axioms commute_all
#print axioms prune
end FastLaw.TM.Seed
