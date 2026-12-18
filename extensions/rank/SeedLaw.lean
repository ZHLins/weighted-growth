import Seed
import RowCover

namespace FastLaw.TM.Seed
open FastLaw.Hom FastLaw.TM.LocalCut
variable {K : Type} [Field K] {d m a r n : ℕ}

theorem eval_zero {B : Set (Mat K d)}
    {f : Mat K d → K} (hf : f ∈ space K d m) (vanish : ∀ Y ∈ B, f Y = 0)
    (X : Mat K d) (hx : sample m X ∈ Submodule.span K (sample m '' B)) : f X = 0 := by
  have eq : ∀ F ∈ Submodule.span K (sample m '' B), F ⟨f,hf⟩ = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨Y,hy,rfl⟩ := h
      exact vanish Y hy
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply,a,b,zero_add]
    | smul c _ _ a => rw [LinearMap.smul_apply,a,smul_zero]
  exact eq _ hx

/-- Zero is handled separately. On every other direction some coordinate
can be used to fill the degree deficit. -/
theorem lower {B : Set (Mat K d)}
    {f : Mat K d → K} (hf : f ∈ space K d n) (pos : 0 < n) (small : n ≤ m)
    (vanish : ∀ Y ∈ B, f Y = 0) (X : Mat K d)
    (hx : sample m X ∈ Submodule.span K (sample m '' B)) : f X = 0 := by
  by_cases zero : X = 0
  · rw [zero]
    exact atZero hf pos
  have h : ∃ i j, X i j ≠ 0 := by
    by_contra! bad
    exact zero (Matrix.ext bad)
  obtain ⟨i,j,ij⟩ := h
  have power (l : ℕ) : (fun Y : Mat K d => (Y i j)^l) ∈ space K d l := by
    induction l with
    | zero => simpa using (constant (d:=d) (1:K))
    | succ l ih => simpa only [pow_succ] using multiply ih (entry i j)
  have hm := multiply hf (power (m-n))
  rw [Nat.add_sub_of_le small] at hm
  have key := eval_zero hm (by intro Y hY; simp [vanish Y hY]) X hx
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ij)

variable {A : Fin a → Mat ℚ d} {Z : Mat ℚ d} {T : List (Mat ℚ d)}

theorem vary (cover : Spans A Z (degree r) T) (hr : 0 < r) (b : Bool)
    (p : Mat ℚ d → Bool → Mat ℚ r)
    (hp : ∀ t i j, (fun X => p X t i j) ∈ space ℚ d (if t = b then 1 else 0))
    (tested : ∀ Y ∈ T, ((pair r).1.map (p Y)).prod = ((pair r).2.map (p Y)).prod)
    (w : List (Fin a)) :
    ((pair r).1.map (p (Z * (w.map A).prod))).prod = ((pair r).2.map (p (Z * (w.map A).prod))).prod := by
  obtain ⟨eq,pos,le⟩ := counts hr b
  ext i j
  have h := wide_word b p hp (pair r).2 i j
  rw [← eq] at h
  have diff := (space ℚ d _).sub_mem (wide_word b p hp (pair r).1 i j) h
  apply sub_eq_zero.mp
  exact lower (B := {x | x ∈ T}) diff pos le (by intro Y hy; simp [tested Y hy]) _ (cover w)

theorem transfer (cover : Spans A Z (degree r) T) (hr : 0 < r)
    (R : Matrix (Fin r) (Fin d) ℚ) (C : Matrix (Fin d) (Fin r) ℚ)
    (test : ∀ X ∈ T, ∀ Y ∈ T,
      ((pair r).1.map (sliced R C X Y)).prod = ((pair r).2.map (sliced R C X Y)).prod)
    (p : Bool → List (Fin a)) :
    let f := fun b => R * (Z * ((p b).map A).prod) * C
    ((pair r).1.map f).prod = ((pair r).2.map f).prod := by
  let q := fun b => Z * ((p b).map A).prod
  have e : (fun b => R * q b * C) = sliced R C (q false) (q true) := by
    funext b; cases b <;> rfl
  dsimp only
  change ((pair r).1.map (fun b => R * q b * C)).prod = _
  rw [e]
  refine vary cover hr false (fun X => sliced R C X (q true)) ?_ ?_ (p false)
  · intro t i j
    cases t
    · exact slice_entry R C i j
    · exact constant (K:=ℚ) (d:=d) ((R * q true * C) i j)
  intro X hx
  refine vary cover hr true (sliced R C X) ?_ (test X hx) (p true)
  intro t i j
  cases t
  · exact constant (K:=ℚ) (d:=d) ((R * X * C) i j)
  · exact slice_entry R C i j

#print axioms lower
#print axioms vary
#print axioms transfer
end FastLaw.TM.Seed
