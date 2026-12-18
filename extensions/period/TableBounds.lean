import RewordStep
import Table

namespace FastLaw.Bareiss
open WG.Height

variable {d k a m s : ℕ} (A : Fin a → Hom.Mat ℚ d)
  (f : Fin k → Hom.Mat ℚ d) (X : Hom.Mat ℚ d)

/-- Every pivot prefix of the old rows, in any order, including the
empty and completed prefixes. The candidate is kept as the last row
and column, and is never used as a pivot. Bounds cover the entire
materialized grid, not just its trailing block. -/
def SafeTable (A : Fin a → Hom.Mat ℚ d) (s m : ℕ)
    (f : Fin k → Hom.Mat ℚ d) (X : Hom.Mat ℚ d) : Prop :=
  (∀ i, extend f X i ∈ Hom.short A (N d+1)) ∧
  ∀ (r : ℕ) (p : Fin r → Fin k), Function.Injective p →
    let G := fun u v => gramEntry (d:=d) u v m
    let F := extend (numerator ∘ f) (numerator X)
    let t := stages G F r (Fin.castSucc ∘ p)
    let B := 2^(2^(33*d^3)*(s+1))
    t.updates = r*(k+1)^2 ∧
    t.view.divisor ≠ 0 ∧ t.view.divisor.natAbs ≤ B ∧
    (∀ i j, (t.view.entry i j).natAbs ≤ B) ∧
    (r < k → ∀ (z : Fin k) (i j : Fin (k+1)),
      t.view.divisor ∣ t.view.top z.castSucc i j ∧
      (t.view.top z.castSucc i j).natAbs ≤ 2^(2^(35*d^3)*(s+1)) ∧
      ((t.advance z.castSucc).view.entry i j).natAbs ≤ B ∧
      (t.advance z.castSucc).view.entry i j * t.view.divisor = t.view.top z.castSucc i j)

theorem safe_table (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k ≤ N d) (hm : m ≤ L d)
    (hf : ∀ i, f i ∈ Hom.short A (N d+1)) (hx : X ∈ Hom.short A (N d+1))
    (h : LinearIndependent ℚ (fun i => Hom.lift m (f i))) : SafeTable A s m f X := by
  have short : ∀ i, extend f X i ∈ Hom.short A (N d+1) := by
    intro i
    induction i using Fin.lastCases <;> simp [extend,hx,hf]
  refine ⟨short,?_⟩
  intro r p hp G F t B
  have le : r ≤ k := by simpa using Fintype.card_le_of_injective p hp
  have ep : F ∘ (Fin.castSucc ∘ p) = numerator ∘ (f ∘ p) := by
    funext i
    simp [F,extend]
  have ea : ∀ i, F i = numerator (extend f X i) := by
    intro i
    induction i using Fin.lastCases <;> simp [F,extend]
  have ec : ∀ i : Fin k, F i.castSucc = numerator (f i) := by
    intro i
    simp [F,extend]
  obtain ⟨view,cost⟩ := stages_correct G F (Fin.castSucc ∘ p)
  rw [ep] at view
  have ih : LinearIndependent ℚ (fun i => Hom.lift m ((f ∘ p) i)) := h.comp p hp
  have fs : ∀ i, (f ∘ p) i ∈ Hom.short A (N d+1) := fun i => hf (p i)
  obtain ⟨nz,divb,entries⟩ := reword_table A (f ∘ p) hd hb (by omega) hm fs ih
  refine ⟨cost,?_⟩
  unfold t
  simp only [Table.advance_view,view]
  refine ⟨nz,divb,?_,?_⟩
  · intro i j
    simp only [State.sample,ea]
    exact entries _ _ (short i) (short j)
  · intro lt z i j
    obtain ⟨_,dvd,_,_,_,_,_,_,top,next⟩ := reword_step A (f ∘ p) hd hb (by omega) hm fs ih
      (f z) (extend f X i) (extend f X j) (hf z) (short i) (short j)
    simp only [State.sample,State.next,State.top,ec]
    rw [ea i,ea j]
    exact ⟨dvd,top,next,Int.ediv_mul_cancel dvd⟩

#print SafeTable
#check safe_table
#print axioms safe_table
end FastLaw.Bareiss
