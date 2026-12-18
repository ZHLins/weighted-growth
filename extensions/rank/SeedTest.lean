import SeedLaw
import BridgeRank

namespace FastLaw.TM.Seed
open FastLaw.Hom FastLaw.TM.LocalCut
variable {d a k : ℕ} {ι : Type} [Fintype ι]

def budget (ι : Type) [Fintype ι] (k : ℕ) : ℕ :=
  Fintype.card ι * 2^(6*k^3)

def table (A : Fin a → Mat ℚ d) (Q : Matrix (Fin d) (Fin k) ℚ)
    (R : ι → Matrix (Fin k) (Fin d) ℚ) (j : ι) :=
  probes A (Q * R j) (degree k) (budget ι k)

/-- Each retained letter transports row spaces. Each discarded letter resets
the row space to a subspace of its own chart. -/
theorem small_table (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin k) ℚ)
    (R : ι → Matrix (Fin k) (Fin d) ℚ) (idx : Fin a → ι)
    (fac : ∀ i, i ∉ B → A i = C i * R (idx i))
    (tr : ∀ j i, i ∈ B → ∃ l, ∃ M : Mat ℚ k, R j * A i = M * R l)
    (hk : 0 < k) (Q : Matrix (Fin d) (Fin k) ℚ) (j : ι) :
    Good A (Q * R j) (degree k) (budget ι k) (table A Q R j) := by
  have chart := Bridge.charts_of_split A B R (fun i hi => ⟨idx i,C i,fac i hi⟩) tr Q j
  apply Cap.start
  intro T sub
  exact (chart.rank _ T sub).trans (Nat.mul_le_mul_left _ ((cap_le k).trans (N_tight k hk)))

/-- Equality with journal growth, using only the seeded selectors.
The left inverse reads the first k rows in the standard embedding. -/
theorem growth (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin k) ℚ)
    (R : ι → Matrix (Fin k) (Fin d) ℚ) (idx : Fin a → ι)
    (fac : ∀ i, i ∉ B → A i = C i * R (idx i))
    (tr : ∀ j i, i ∈ B → ∃ l, ∃ M : Mat ℚ k, R j * A i = M * R l)
    (hk : 0 < k) (Q : Matrix (Fin d) (Fin k) ℚ)
    (P : Matrix (Fin k) (Fin d) ℚ) (inv : P * Q = 1)
    (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔
      (¬ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∧
        ∀ i, i ∉ B → ∀ X ∈ table A Q R (idx i), ∀ Y ∈ table A Q R (idx i),
          ¬ Fails (sliced P (C i) X Y) := by
  let z := Case.mk d a hd ha A
  have sub : WG.Journal.Subexp A ↔ ¬ WG.Public.Free A := by
    rw [← Task.journal z, ← (homogeneous A hd ha).2.1]
    change answer A = true ↔ ¬ answer A = false
    cases answer A <;> simp
  have spec := small_table A B C R idx fac tr hk Q
  rw [sub,free_iff_test A B C (fun i => R (idx i)) fac hk]
  simp only [not_or,not_exists,not_and]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi X hx Y hy f
    obtain ⟨u,_,eu⟩ := (spec (idx i)).2.1 _ hx
    obtain ⟨v,_,ev⟩ := (spec (idx i)).2.1 _ hy
    let w : Bool → List (Fin a) := fun b => if b then v else u
    have e : (fun b => R (idx i) * ((w b).map A).prod * C i) = sliced P (C i) X Y := by
      funext b
      cases b <;> simp [sliced,w,← eu,← ev,← Matrix.mul_assoc,inv]
    exact h i hi w (by rwa [e])
  · intro h i hi w f
    apply f
    have eq := transfer (spec (idx i)).2.2 hk P (C i)
      (fun X hx Y hy => not_not.mp (h i hi X hx Y hy)) w
    simpa only [← Matrix.mul_assoc,inv,Matrix.one_mul] using eq

#print axioms small_table
#print axioms growth
end FastLaw.TM.Seed
