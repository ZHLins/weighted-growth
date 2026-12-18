import ActionProof

namespace FastLaw.TM.Detect
open FastLaw.Hom LocalCut Stable
variable {a d r : ℕ} (A : Fin a → Mat ℚ d)
  (C : Rect ℚ d r) (R : Rect ℚ r d)

noncomputable section

def ambient : Subalgebra ℚ (Mat ℚ d) := Algebra.adjoin ℚ (Set.range A)

def shiftRight (i : Fin a) : Module.End ℚ (ambient A) where
  toFun x := x * (⟨A i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ : ambient A)
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

theorem shift_word (u : List (Fin a)) (x : ambient A) :
    (action (shiftRight A) u x : Mat ℚ d) = (x : Mat ℚ d) * val A u := by
  induction u generalizing x with
  | nil => change (x : Mat ℚ d) = (x : Mat ℚ d) * 1; rw [mul_one]
  | cons i u ih =>
    change (action (shiftRight A) u (shiftRight A i x) : Mat ℚ d) = _
    rw [ih]
    change (x : Mat ℚ d) * A i * val A u = (x : Mat ℚ d) * (A i * val A u)
    rw [mul_assoc]

def corner : Subalgebra ℚ (Mat ℚ r) :=
  Algebra.adjoin ℚ (Set.range fun x : ambient A => R * (x : Mat ℚ d) * C)

def extract : (ambient A) →ₗ[ℚ] (corner A C R) where
  toFun x := ⟨R * (x : Mat ℚ d) * C, Algebra.subset_adjoin ⟨x, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change R * ((x : Mat ℚ d) + (y : Mat ℚ d)) * C = R * (x : Mat ℚ d) * C + R * (y : Mat ℚ d) * C
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t x := by
    apply Subtype.ext
    change R * (t • (x : Mat ℚ d)) * C = t • (R * (x : Mat ℚ d) * C)
    rw [Matrix.mul_smul, Matrix.smul_mul]

def outputMap := (Central.detect (corner A C R)).comp (extract A C R)

def model := inducedLetters (shiftRight A) (outputMap A C R)

theorem model_factors : Factors A (model A C R) := by
  apply factors_action
  intro u v e
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [shift_word,shift_word,e]

theorem model_observes : Observes A C R (model A C R) := by
  apply reads_central A C R (shiftRight A) (1 : ambient A) _ (extract A C R)
  intro u
  change R * (action (shiftRight A) u 1 : Mat ℚ d) * C = _
  rw [shift_word]
  change R * (1 * val A u) * C = _
  rw [one_mul]
  rfl

/-- The subalgebras, quotient spaces and right actions are constructed
from the input. There is no assumption on the spectra of the letters. -/
theorem central_growth (B : Set (Fin a))
    (c : Fin a → Rect ℚ d r) (s : Fin a → Rect ℚ r d)
    (fac : ∀ i, i ∉ B → A i = c i * s i) (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔
      (¬ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∧
      ∀ i, i ∉ B → ¬ WG.Public.Free (model A (c i) (s i)) :=
  growth A B c s fac (fun i => model A (c i) (s i))
    (fun i _ => model_factors A (c i) (s i))
    (fun i _ => model_observes A (c i) (s i)) hd ha

#print axioms shift_word
#print axioms model_factors
#print axioms model_observes
#print axioms central_growth
end
end FastLaw.TM.Detect
