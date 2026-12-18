import Further
import LocalEquivalence
import Threshold
import FCLarge
import LocalGrowth
import Characterization
import SharpPower
import FastC
import AllInputs
import QuarticSpace

/- Theorem B with all three predicates on the displayed semigroup.
   The generators enter only through generation and the word balls. -/
theorem BodyCheck.matrix_on_S {K : Type*} [Field K] {d s : ℕ}
    (hd : 0 < d) (hs : 0 < s)
    (S : Subsemigroup (Matrix (Fin d) (Fin d) K))
    (A : Fin s → Matrix (Fin d) (Fin d) K)
    (gen : Subsemigroup.closure (Set.range A) = S) :
    (WG.Journal.Subexp A ↔ ¬ WG.Journal.FreeInside S) ∧
    (¬ WG.Journal.FreeInside S ↔
      ∃ u v : List Bool, u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧
        ∀ p : Bool → Matrix (Fin d) (Fin d) K, (∀ i, p i ∈ S) →
          (u.map p).prod = (v.map p).prod) := by
  subst S
  obtain ⟨growth, law⟩ := WG.Public.matrix A hd hs
  exact ⟨(WG.Journal.real_ball_iff A).trans growth, law⟩

/- The concrete spaces used for Theorem 6.2 have countable infinite bases,
   including when the field itself is uncountable. -/
open InfiniteGrowth in
theorem BodyCheck.countable_bases (K : Type) [Field K] :
    Nonempty (Module.Basis ℕ K (Space K)) ∧
    Nonempty (Module.Basis ℕ K (BinarySpace K)) := by
  let I := List (Fin 4)
  let b : Module.Basis I K (Space K) := Finsupp.basisSingleOne
  let c : Module.Basis (I ⊕ I) K (Fin 2 → Space K) :=
    (b.prod b).map (LinearEquiv.finTwoArrow K (Space K)).symm
  obtain ⟨u⟩ := (inferInstance : Nonempty (I ≃ ℕ))
  obtain ⟨v⟩ := (inferInstance : Nonempty ((I ⊕ (I ⊕ I)) ≃ ℕ))
  exact ⟨⟨b.reindex u⟩, ⟨(b.prod c).reindex v⟩⟩

/- Direct check of Proposition 6.1 with the original pair of Theorem C.
   There is no finite generation hypothesis on S. -/
theorem BodyCheck.local_theoremC_word {d : ℕ} (hd : 0 < d)
    (S : Subsemigroup (Matrix (Fin d) (Fin d) ℚ)) :
    ShortLaw.LocallySlow S ↔
      ∀ p : Bool → Matrix (Fin d) (Fin d) ℚ, (∀ i, p i ∈ S) →
        ((WG.Uniform.pair d).1.map p).prod = ((WG.Uniform.pair d).2.map p).prod := by
  constructor
  · intro slow p hp
    let A := fun i : Fin 2 => p (decide (i = 1))
    have sl := slow 2 (by decide) A (fun _ => hp _)
    have nf := ((WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd (by decide)).1).mp sl
    exact (WG.Uniform.fixed_iff A hd).mpr nf p (ShortLaw.on_pair p)
  · intro h
    apply (ShortLaw.local_matrix hd S).mpr
    rintro ⟨p,mem,inj⟩
    obtain ⟨a,b,ne,_⟩ := WG.Uniform.pairInfo d
    exact ne (inj _ _ a b (h p mem))

/- One and the same input, output bit, test and pair of words.
   The devices and the coefficient are chosen before the input dimension. -/
open WG.Tape WG.EndToEnd in
theorem BodyCheck.rational_pipeline :
  ∃ p q : Op, ∃ f : ℕ → ℕ,
    ComputesFactor q f ∧
    Finite (WG.Single.Control (WG.Multi.size p) (WG.Multi.width p)) ∧
    Finite (Option (WG.Single.Cell (WG.Multi.width p))) ∧
    Function.Injective (WG.Single.letter (WG.Multi.width p)) ∧
    ∀ d : ℕ, 0 < d → ∀ s : ℕ, 0 < s → ∀ A : Fin s → Matrix (Fin d) (Fin d) ℚ,
      let u := inputBits d (WG.MachineC.input A)
      ∃ b : Bool,
        (∃ t ≤ 2 * f d * u.length^6,
          WG.Multi.run (WG.Multi.machine p) t (WG.Multi.boot p (init u)) =
            WG.Multi.stopped p (init [b])) ∧
        (∃ t ≤ (8*(f d)^2 + 12*f d + 2) * u.length^12,
          (WG.Single.run (WG.Multi.machine p) t (WG.Single.start p u)).q = .done b) ∧
        (b = true ↔ WG.Journal.Subexp A) ∧
        (b = false ↔ WG.Public.Free A) ∧
        (b = true ↔ WG.Uniform.Holds A (WG.Uniform.pair d).1 (WG.Uniform.pair d).2) ∧
        b = WG.Uniform.verdict A ∧
        (WG.Uniform.basisList A).length ≤ (d^2 + WG.Uniform.L d).choose (WG.Uniform.L d) ∧
        (WG.Uniform.pair d).1 ≠ (WG.Uniform.pair d).2 ∧
        (WG.Uniform.pair d).1.length = WG.Uniform.L d ∧
        (WG.Uniform.pair d).2.length = WG.Uniform.L d := by
  obtain ⟨p,q,f,c,a,h,e,run⟩ := WG.EndToEnd.full_time
  refine ⟨p,q,f,c,a,h,e,?_⟩
  intro d hd s hs A
  obtain ⟨b,m,t,yes,no,law⟩ := run d hd s hs A
  obtain ⟨_,_,ne,len1,len2⟩ := WG.Uniform.pairInfo d
  have agree : b = WG.Uniform.verdict A :=
    Bool.eq_iff_iff.mpr (yes.trans (WG.Uniform.testGrowth A hd hs).symm)
  refine ⟨b,m,t,yes.trans (WG.Journal.real_ball_iff A).symm,no,law,
    agree,?_,ne,len1,len2⟩
  rw [sq]
  exact (WG.Uniform.basisBound A).1

#print WG.Rate.omegaRate
#print WG.Journal.Subexp
#print WG.Journal.Weak
#print WG.Journal.FreeInside
#print WG.Uniform.verdict
#print WG.Public.ball
#print WG.Public.Free
#print WG.Public.Law
#print WG.Journal.LinearClaim
#print WG.Uniform.TheoremC
#print WG.EndToEnd.FullTime
#print ShortLaw.LocallySlow
#print InfiniteGrowth.Alternative
#print InfiniteGrowth.Restricted
#check WG.Rate.rateEquality
#print axioms WG.Rate.rateEquality
#check WG.Large.theoremA
#print axioms WG.Large.theoremA
#check WG.Gr.separate
#print axioms WG.Gr.separate
#check WG.Large.conjecture46
#print axioms WG.Large.conjecture46
#check FCGrowth.large_of_generated
#print axioms FCGrowth.large_of_generated
#check WG.Large.conjecture45
#print axioms WG.Large.conjecture45
#check LocalEquivalence.matrix413
#print axioms LocalEquivalence.matrix413
#check WG.Passage.locallyVirtual
#print axioms WG.Passage.locallyVirtual
#check WG.Forward.linear
#print axioms WG.Forward.linear
#check WG.Rail.frames
#print axioms WG.Rail.frames
#check WG.Width.matrix
#print axioms WG.Width.matrix
#check WG.Public.matrix
#print axioms WG.Public.matrix
#check WG.Journal.conjecture44
#print axioms WG.Journal.conjecture44
#check WG.FGWord.proposition61
#print axioms WG.FGWord.proposition61
#check WG.Many.representatives
#print axioms WG.Many.representatives
#check WG.Uniform.theoremC
#print axioms WG.Uniform.theoremC
#check WG.Uniform.basisBound
#print axioms WG.Uniform.basisBound
#check WG.Uniform.fixed_iff
#print axioms WG.Uniform.fixed_iff
#check WG.EndToEnd.full_time
#print axioms WG.EndToEnd.full_time
#check FastLaw.period_exact
#print axioms FastLaw.period_exact
#check FastLaw.shortest
#print axioms FastLaw.shortest
#check FastLaw.theoremC
#print axioms FastLaw.theoremC
#check FastLaw.TM.all_inputs
#print axioms FastLaw.TM.all_inputs
#check FastLaw.TM.rational_quartic
#print axioms FastLaw.TM.rational_quartic
#check ShortLaw.local_matrix
#print axioms ShortLaw.local_matrix
#check ShortLaw.local_rational
#print axioms ShortLaw.local_rational
#check Constants.real_dimension
#print axioms Constants.real_dimension
#check InfiniteGrowth.counterexample
#print axioms InfiniteGrowth.counterexample
#check InfiniteGrowth.binary_counterexample
#print axioms InfiniteGrowth.binary_counterexample
#check InfiniteGrowth.every_space
#print axioms InfiniteGrowth.every_space
#check InfiniteGrowth.characterization
#print axioms InfiniteGrowth.characterization
#check BodyCheck.local_theoremC_word
#print axioms BodyCheck.local_theoremC_word
#check BodyCheck.rational_pipeline
#print axioms BodyCheck.rational_pipeline
#check BodyCheck.matrix_on_S
#print axioms BodyCheck.matrix_on_S
#check BodyCheck.countable_bases
#print axioms BodyCheck.countable_bases
