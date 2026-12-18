import SeedTest

namespace FastLaw.TM.Observe
open FastLaw.Hom FastLaw.TM.LocalCut
variable {d a r k : ℕ} {ι : Type} [Fintype ι]

/-- The range of E contains the columns of C and is invariant under A. -/
structure Projection (A : Fin a → Mat ℚ d) (C : Matrix (Fin d) (Fin r) ℚ)
    (E : Mat ℚ d) : Prop where
  idem : E * E = E
  fixes : E * C = C
  stable : ∀ j, E * A j * E = A j * E

def letters (A : Fin a → Mat ℚ d) (E : Mat ℚ d) := fun j => A j * E

/-- The appended projector makes every word, including the empty one,
agree with the original action on the invariant range. -/
theorem word (A : Fin a → Mat ℚ d) (E : Mat ℚ d)
    (stable : ∀ j, E * A j * E = A j * E)
    (Z : Mat ℚ d) (w : List (Fin a)) :
    Z * E * (w.map (letters A E)).prod = Z * (w.map A).prod * E := by
  have step (i) : E * (A i * E) = A i * E := by
    rw [← Matrix.mul_assoc,stable]
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w j ih =>
    simp only [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    rw [← mul_assoc,ih]
    simp only [letters,Matrix.mul_assoc,step]

theorem readout (A : Fin a → Mat ℚ d) (C : Matrix (Fin d) (Fin r) ℚ)
    (R : Matrix (Fin r) (Fin d) ℚ) (E : Mat ℚ d) (h : Projection A C E)
    (Q : Matrix (Fin d) (Fin r) ℚ) (P : Matrix (Fin r) (Fin d) ℚ) (inv : P * Q = 1)
    (w : List (Fin a)) :
    P * (Q * R * E * (w.map (letters A E)).prod) * C = R * (w.map A).prod * C := by
  rw [word A E h.stable]
  simp only [Matrix.mul_assoc,h.fixes]
  simp only [← Matrix.mul_assoc,inv,Matrix.one_mul]

def budget (ι : Type) [Fintype ι] (k r : ℕ) :=
  Fintype.card ι * bound k (degree r)

def table (A : Fin a → Mat ℚ d) (Q : Matrix (Fin d) (Fin r) ℚ)
    (R : Matrix (Fin r) (Fin d) ℚ) (E : Mat ℚ d) (N : ℕ) :=
  Seed.probes (letters A E) (Q * R * E) (degree r) N

theorem small_table (A : Fin a → Mat ℚ d) (Q : Matrix (Fin d) (Fin r) ℚ)
    (R : Matrix (Fin r) (Fin d) ℚ) (E : Mat ℚ d)
    (U : Matrix (Fin d) (Fin k) ℚ) (V : ι → Matrix (Fin k) (Fin d) ℚ)
    (chart : Bridge.Charts (letters A E) (Q * R * E) U V) :
    Seed.Good (letters A E) (Q * R * E) (degree r) (budget ι k r)
      (table A Q R E (budget ι k r)) := by
  apply Seed.Cap.start
  exact chart.rank (degree r)

/-- Each discarded letter has its own invariant range, family of right
factors and width. The tested law is always the law in dimension r. -/
theorem growth (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    (E : Fin a → Mat ℚ d) (proj : ∀ i, i ∉ B → Projection A (C i) (E i))
    (Q : Matrix (Fin d) (Fin r) ℚ) (P : Matrix (Fin r) (Fin d) ℚ) (inv : P * Q = 1)
    (I : Fin a → Type) [∀ i, Fintype (I i)] (width : Fin a → ℕ)
    (U : ∀ i, Matrix (Fin d) (Fin (width i)) ℚ)
    (V : ∀ i, I i → Matrix (Fin (width i)) (Fin d) ℚ)
    (chart : ∀ i, i ∉ B → Bridge.Charts (letters A (E i)) (Q * R i * E i) (U i) (V i))
    (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔
      (¬ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∧
        ∀ i, i ∉ B →
          ∀ X ∈ table A Q (R i) (E i) (budget (I i) (width i) r),
          ∀ Y ∈ table A Q (R i) (E i) (budget (I i) (width i) r),
          ¬ Fails (sliced P (C i) X Y) := by
  let z := Case.mk d a hd ha A
  have sub : WG.Journal.Subexp A ↔ ¬ WG.Public.Free A := by
    rw [← Task.journal z, ← (homogeneous A hd ha).2.1]
    change answer A = true ↔ ¬ answer A = false
    cases answer A <;> simp
  have spec := fun i hi => small_table A Q (R i) (E i) (U i) (V i) (chart i hi)
  have obs := fun i hi => readout A (C i) (R i) (E i) (proj i hi) Q P inv
  rw [sub,free_iff_test A B C R fac hr]
  simp only [not_or,not_exists,not_and]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi X hx Y hy f
    obtain ⟨u,_,eu⟩ := (spec i hi).2.1 _ hx
    obtain ⟨v,_,ev⟩ := (spec i hi).2.1 _ hy
    let w : Bool → List (Fin a) := fun b => if b then v else u
    have e : (fun b => R i * ((w b).map A).prod * C i) = sliced P (C i) X Y := by
      funext b
      cases b <;> simp [sliced,w,← eu,← ev,obs i hi]
    exact h i hi w (by rwa [e])
  · intro h i hi w f
    apply f
    have eq := Seed.transfer (spec i hi).2.2 hr P (C i)
      (fun X hx Y hy => not_not.mp (h i hi X hx Y hy)) w
    simpa only [obs i hi] using eq

#print axioms word
#print axioms readout
#print axioms small_table
#print axioms growth
end FastLaw.TM.Observe
