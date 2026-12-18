import Silent
import DetectFree

namespace FastLaw.TM.Detect
noncomputable section
open FastLaw.Hom Stable LocalCut
variable {a d r : ℕ} {V W : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]

/-- Right action on the quotient. Opposite composition reads words in input order. -/
def inducedLetters (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W) :=
  fun i => MulOpposite.op (descend T H i)

theorem read_action (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W) (w : List (Fin a)) :
    val (inducedLetters T H) w = MulOpposite.op (action (descend T H) w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change inducedLetters T H i * val (inducedLetters T H) w = _
    rw [ih]
    rfl

theorem factors_action (A : Fin a → Mat ℚ d)
    (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W)
    (right : ∀ u v, val A u = val A v → action T u = action T v) :
    Factors A (inducedLetters T H) := by
  intro u v h
  rw [read_action,read_action]
  apply congrArg
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (silent T H).mkQ_surjective x
  rw [induced,induced,right u v h]

theorem reads_commuting (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (T : Fin a → Module.End ℚ V) (H : V →ₗ[ℚ] W) (z : V)
    (read : ∀ u v, H (action T u z) = H (action T v z) →
      localValue A C R u * localValue A C R v = localValue A C R v * localValue A C R u) :
    Observes A C R (inducedLetters T H) := by
  intro u v h
  rw [read_action,read_action] at h
  exact read u v (output T H (MulOpposite.op_injective h) z)

/-- An algebra-valued lift of the readout. No simplicity, radical condition
or upper-triangular splitting is needed. -/
theorem reads_central (A : Fin a → Mat ℚ d) (C : Rect ℚ d r) (R : Rect ℚ r d)
    (T : Fin a → Module.End ℚ V) (z : V)
    (S : Subalgebra ℚ (Mat ℚ r)) (L : V →ₗ[ℚ] S)
    (read : ∀ u, (L (action T u z) : Mat ℚ r) = localValue A C R u) :
    Observes A C R (inducedLetters T ((Central.detect S).comp L)) := by
  apply reads_commuting _ _ _ _ _ z
  intro u v e
  have h := Central.commute (A:=S) (x:=L (action T u z)) (y:=L (action T v z)) e
  rw [← read u,← read v]
  exact congrArg (fun x : S => (x : Mat ℚ r)) h

theorem growth (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Rect ℚ d r) (R : Fin a → Rect ℚ r d)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    {D : Fin a → Type} [∀ i, Monoid (D i)] (G : ∀ i, Fin a → D i)
    (factors : ∀ i, i ∉ B → Factors A (G i))
    (obs : ∀ i, i ∉ B → Observes A (C i) (R i) (G i))
    (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔
      (¬ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∧
      ∀ i, i ∉ B → ¬ WG.Public.Free (G i) := by
  let z := Case.mk d a hd ha A
  have sub : WG.Journal.Subexp A ↔ ¬ WG.Public.Free A := by
    rw [← Task.journal z, ← (homogeneous A hd ha).2.1]
    change answer A = true ↔ ¬ answer A = false
    cases answer A <;> simp
  rw [sub,decomposition A B C R fac G factors obs]
  simp only [not_or,not_exists,not_and]

#print axioms factors_action
#print axioms reads_commuting
#print axioms reads_central
#print axioms growth
end
end FastLaw.TM.Detect
