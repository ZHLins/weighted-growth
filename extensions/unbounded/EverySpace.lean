import BinaryBound
import Mathlib.LinearAlgebra.Basis.Prod

namespace InfiniteGrowth
open WG.Public WG.Journal

section
variable (K V : Type) [Field K] [AddCommGroup V] [Module K V]

/-- Embed the three countable summands into an infinite basis, and split
the resulting linear injection. The field may be uncountable. -/
theorem binary_split (h : ¬ FiniteDimensional K V) :
    ∃ (i : BinarySpace K →ₗ[K] V) (p : V →ₗ[K] BinarySpace K),
      Function.LeftInverse p i := by
  let I := List (Fin 4)
  let b : Module.Basis I K (Space K) := Finsupp.basisSingleOne
  let c : Module.Basis (I ⊕ I) K (Fin 2 → Space K) :=
    (b.prod b).map (LinearEquiv.finTwoArrow K (Space K)).symm
  let B := Module.Basis.ofVectorSpace K V
  have : Infinite (Module.Basis.ofVectorSpaceIndex K V) :=
    ⟨fun _ => h B.finiteDimensional_of_finite⟩
  obtain ⟨f⟩ := nonempty_embedding_nat (I ⊕ (I ⊕ I))
  let g := f.trans (Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex K V))
  let i := (b.prod c).constr K (B ∘ g)
  have hi : Function.Injective i :=
    (b.prod c).injective_constr_of_linearIndependent (B.linearIndependent.comp g g.injective)
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨i,p,fun x => LinearMap.congr_fun hp x⟩
end

section
variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable (i : U →ₗ[K] V) (p : V →ₗ[K] U) (h : Function.LeftInverse p i)

/-- Extend an endomorphism by zero on the kernel of the retraction. -/
def extendZero (f : Module.End K U) : Module.End K V := i.comp (f.comp p)

include h

theorem extend_mul (f g : Module.End K U) :
    extendZero i p (f*g) = extendZero i p f * extendZero i p g := by
  apply LinearMap.ext
  intro x
  change i (f (g (p x))) = i (f (p (i (g (p x)))))
  rw [h (g (p x))]

theorem extend_injective : Function.Injective (extendZero i p) := by
  intro f g e
  apply LinearMap.ext
  intro x
  have eq := LinearMap.congr_fun e (i x)
  change i (f (p (i x))) = i (g (p (i x))) at eq
  rw [h x] at eq
  exact h.injective eq

/-- The extension can send the identity to a proper projection. Positive
words have the required product formula without an assumption on the unit. -/
theorem extend_word {s : ℕ} (A : Fin s → Module.End K U) (w : List (Fin s)) (hw : w ≠ []) :
    (w.map (extendZero i p ∘ A)).prod = extendZero i p (w.map A).prod := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases e : w = []
    · subst w
      simp
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        ih e, extend_mul i p h]
      rfl

theorem extend_pow (f : Module.End K U) (k : ℕ) :
    (extendZero i p f)^(k+1) = extendZero i p (f^(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ _ (k+1), pow_succ f (k+1), ih, extend_mul i p h]

theorem extend_ball {s : ℕ} (A : Fin s → Module.End K U) (n : ℕ) :
    (ball (extendZero i p ∘ A) n).ncard = (ball A n).ncard := by
  rw [← imageBall (extendZero i p ∘ A) A (extendZero i p) (extend_mul i p h) (fun _ => rfl) n,
    Set.ncard_image_of_injective _ (extend_injective i p h)]

end

/-- Every infinite-dimensional vector space over a field admits a pair
of operators with pointwise eventual annihilation and exponential growth. -/
theorem every_space (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    (h : ¬ FiniteDimensional K V) :
    ∃ A : Fin 2 → Module.End K V,
      (∀ x : V, ∃ N : ℕ, ∀ w : List (Fin 2), N ≤ w.length → (w.map A).prod x = 0) ∧
      (∀ w : List (Fin 2), w ≠ [] → (w.map A).prod ^ 5 = 0) ∧
      Law A ∧ ¬ Free A ∧ (∀ n : ℕ, 2 ≤ n → 2^(n/2) ≤ (ball A n).ncard) ∧
      ¬ Weak (fun n => (ball A n).ncard) ∧ ¬ Roots (fun n => (ball A n).ncard) ∧
      (A 0)^4 ≠ 0 := by
  obtain ⟨i,p,hp⟩ := binary_split K V h
  let A := extendZero i p ∘ binary K
  have ez : extendZero i p 0 = 0 := by
    apply LinearMap.ext
    intro x
    exact map_zero i
  have kills (x : V) : ∃ N : ℕ, ∀ w : List (Fin 2), N ≤ w.length → (w.map A).prod x = 0 := by
    obtain ⟨m,hm⟩ := binary_local K (p x)
    refine ⟨m+1,fun w hw => ?_⟩
    have ne : w ≠ [] := by rintro rfl; simp at hw
    unfold A
    rw [extend_word i p hp _ _ ne]
    change i ((w.map (binary K)).prod (p x)) = 0
    rw [hm w (by omega), map_zero]
  have fifth (w : List (Fin 2)) (hw : w ≠ []) : (w.map A).prod ^ 5 = 0 := by
    unfold A
    rw [extend_word i p hp _ _ hw]
    exact (extend_pow i p hp _ 4).trans ((congrArg (extendZero i p) (binary_fifth K w hw)).trans ez)
  have growth (n : ℕ) (hn : 2 ≤ n) : 2^(n/2) ≤ (ball A n).ncard := by
    unfold A
    rw [extend_ball i p hp]
    exact binary_growth K n hn
  obtain ⟨law,nf⟩ := power_law A (by decide : 0 < 5) fifth
  have fast := not_weak (g := fun n => (ball A n).ncard) growth
  refine ⟨A,kills,fifth,law,nf,growth,fast,fun e => fast (roots_weak e),?_⟩
  intro zero
  apply binary_fourth_ne K
  apply extend_injective i p hp
  exact (extend_pow i p hp _ 3).symm.trans (zero.trans ez.symm)

#check every_space
#print axioms binary_split
#print axioms extend_mul
#print axioms extend_injective
#print axioms extend_word
#print axioms extend_pow
#print axioms extend_ball
#print axioms every_space

end InfiniteGrowth
