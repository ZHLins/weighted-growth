import PolySpace

namespace FastLaw.TM.LocalCut
open FastLaw.Hom
variable {d a r m n : ℕ}

/-- Right and left factors may be rectangular. Only the middle term
depends on a word in the original alphabet. -/
theorem slice_entry (R : Matrix (Fin r) (Fin d) ℚ) (C : Matrix (Fin d) (Fin r) ℚ)
    (i j : Fin r) : (fun X : Mat ℚ d => (R * X * C) i j) ∈ space ℚ d 1 := by
  have left (k : Fin d) : (fun X : Mat ℚ d => (R * X) i k) ∈ space ℚ d 1 := by
    have t := (space ℚ d 1).sum_mem (t := Finset.univ)
      (fun p _ => (space ℚ d 1).smul_mem (R i p) (entry p k))
    simpa only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      using (show (fun X : Mat ℚ d => ∑ p, R i p * X p k) ∈ space ℚ d 1 from by
        convert t using 1
        funext X
        simp [Finset.sum_apply])
  have h := (space ℚ d 1).sum_mem (t := Finset.univ)
    (fun k _ => (space ℚ d 1).smul_mem (C k j) (left k))
  convert h using 1
  funext X
  simp [Matrix.mul_apply,Finset.sum_apply,mul_comm]

theorem wide_mul {f g : Mat ℚ d → Mat ℚ r}
    (hf : ∀ i j, (fun X => f X i j) ∈ space ℚ d n)
    (hg : ∀ i j, (fun X => g X i j) ∈ space ℚ d m) :
    ∀ i j, (fun X => (f X * g X) i j) ∈ space ℚ d (n+m) := by
  intro i j
  have h := (space ℚ d (n+m)).sum_mem
    (t := Finset.univ) (fun k _ => multiply (hf i k) (hg k j))
  have eq : (fun X => (f X * g X) i j) = ∑ k, fun X => f X i k * g X k j := by
    funext X
    rw [Matrix.mul_apply, Finset.sum_apply]
  exact eq ▸ h

theorem wide_word (b : Bool) (p : Mat ℚ d → Bool → Mat ℚ r)
    (hp : ∀ t i j, (fun X => p X t i j) ∈ space ℚ d (if t = b then 1 else 0))
    (u : List Bool) (i j : Fin r) :
    (fun X => (u.map (p X)).prod i j) ∈ space ℚ d (u.count b) := by
  induction u generalizing i j with
  | nil => exact constant _
  | cons t w ih =>
    have h := wide_mul (f := fun X => p X t) (g := fun X => (w.map (p X)).prod)
      (hp t) ih i j
    rw [List.count_cons]
    cases t <;> cases b <;> simpa [Nat.add_comm] using h

def probes (A : Fin a → Mat ℚ d) (r : ℕ) : List (Mat ℚ d) :=
  1 :: select A (degree r) (reject (degree r))

theorem probe_spec (A : Fin a → Mat ℚ d) (r : ℕ) :
    (probes A r).length ≤ bound d (degree r) + 1 ∧
    (∀ X ∈ probes A r, ∃ w : List (Fin a), w.length ≤ bound d (degree r) ∧
      (w.map A).prod = X) ∧ Covers A (degree r) {x | x ∈ probes A r} := by
  have t := selected A (degree r) _ (reject_iff _)
  refine ⟨Nat.succ_le_succ t.1,?_,?_⟩
  · intro X mem
    rcases List.mem_cons.mp mem with rfl | prev
    · exact ⟨[],by simp,by simp⟩
    obtain ⟨w,_,le,eq⟩ := t.2.1 _ prev
    exact ⟨w,le,eq⟩
  intro X hx
  exact Submodule.span_mono (Set.image_mono (show
    {x | x ∈ select A (degree r) (reject (degree r))} ⊆ {x | x ∈ probes A r} from
    fun _ h => List.mem_cons_of_mem _ h)) (t.2.2 X hx)

variable {A : Fin a → Mat ℚ d}

theorem extend_one (hr : 0 < r) (b : Bool)
    (p : Mat ℚ d → Bool → Mat ℚ r)
    (hp : ∀ t i j, (fun X => p X t i j) ∈ space ℚ d (if t = b then 1 else 0))
    (tested : ∀ Y ∈ probes A r, ((pair r).1.map (p Y)).prod = ((pair r).2.map (p Y)).prod)
    (w : List (Fin a)) :
    ((pair r).1.map (p (w.map A).prod)).prod = ((pair r).2.map (p (w.map A).prod)).prod := by
  by_cases e : w = []
  · subst w
    exact tested _ List.mem_cons_self
  have hx := shortMem A w.length (show (w.map A).prod ∈ short A w.length from ⟨w,e,le_rfl,rfl⟩)
  obtain ⟨eq,pos,le⟩ := counts hr b
  ext i j
  have h := wide_word b p hp (pair r).2 i j
  rw [← eq] at h
  have diff := (space ℚ d _).sub_mem (wide_word b p hp (pair r).1 i j) h
  apply sub_eq_zero.mp
  exact lower_degree (probe_spec A r).2.2 diff pos le (by intro Y hy; simp [tested Y hy]) _ hx

def sliced (R : Matrix (Fin r) (Fin d) ℚ) (C : Matrix (Fin d) (Fin r) ℚ)
    (X Y : Mat ℚ d) (b : Bool) := R * (if b then Y else X) * C

theorem slice_law (hr : 0 < r)
    (R : Matrix (Fin r) (Fin d) ℚ) (C : Matrix (Fin d) (Fin r) ℚ)
    (test : ∀ X ∈ probes A r, ∀ Y ∈ probes A r,
      ((pair r).1.map (sliced R C X Y)).prod = ((pair r).2.map (sliced R C X Y)).prod)
    (p : Bool → List (Fin a)) :
    let f := fun b => R * ((p b).map A).prod * C
    ((pair r).1.map f).prod = ((pair r).2.map f).prod := by
  let q := fun b => ((p b).map A).prod
  have e : (fun b => R * q b * C) = sliced R C (q false) (q true) := by
    funext b; cases b <;> rfl
  dsimp only
  change ((pair r).1.map (fun b => R * q b * C)).prod = _
  rw [e]
  refine extend_one (A:=A) hr false (fun X => sliced R C X (q true)) ?_ ?_ (p false)
  · intro t i j
    cases t
    · exact slice_entry R C i j
    · exact constant (K:=ℚ) (d:=d) ((R * q true * C) i j)
  intro X hx
  refine extend_one (A:=A) hr true (sliced R C X) ?_ (test X hx) (p true)
  intro t i j
  cases t
  · exact constant (K:=ℚ) (d:=d) ((R * X * C) i j)
  · exact slice_entry R C i j

#print axioms slice_entry
#print axioms probe_spec
#print axioms extend_one
#print axioms slice_law
end FastLaw.TM.LocalCut
