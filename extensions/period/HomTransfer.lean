import HomSelect

namespace FastLaw.Hom
variable {K : Type} [Field K] {d m s n : ℕ}

theorem atZero {f : Mat K d → K} (h : f ∈ space K d n) (pos : 0 < n) :
    f 0 = 0 := by
  induction h using Submodule.span_induction with
  | zero => rfl
  | add x y _ _ hx hy => simp [hx,hy]
  | smul a x _ hx => simp [hx]
  | mem f hf =>
    obtain ⟨t,rfl⟩ := hf
    have non : 0 < (t : Multiset (Slot d)).card := by simpa using pos
    obtain ⟨⟨a,b⟩,h⟩ := Multiset.card_pos_iff_exists_mem.mp non
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨(a,b),h,rfl⟩)

theorem dual_zero {A : Fin s → Mat K d} {B : Set (Mat K d)} (cover : Covers A m B)
    {f : Mat K d → K} (hf : f ∈ space K d m) (vanish : ∀ Y ∈ B, f Y = 0)
    (X : Mat K d) (hx : X ∈ Subsemigroup.closure (Set.range A)) : f X = 0 := by
  have eq : ∀ F ∈ Submodule.span K (sample m '' B), F ⟨f,hf⟩ = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨Y,hy,rfl⟩ := h
      exact vanish Y hy
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply,a,b,zero_add]
    | smul c _ _ a => rw [LinearMap.smul_apply,a,smul_zero]
  exact eq _ (cover X hx)

/-- Zero is handled separately. On every other direction some coordinate
can be used to fill the degree deficit. -/
theorem lower_degree {A : Fin s → Mat K d} {B : Set (Mat K d)} (cover : Covers A m B)
    {f : Mat K d → K} (hf : f ∈ space K d n) (pos : 0 < n) (small : n ≤ m)
    (vanish : ∀ Y ∈ B, f Y = 0) (X : Mat K d)
    (hx : X ∈ Subsemigroup.closure (Set.range A)) : f X = 0 := by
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
  have key := dual_zero cover hm (by intro Y hY; simp [vanish Y hY]) X hx
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero _ ij)

theorem word_entry (b : Bool) (p : Mat K d → Bool → Mat K d)
    (hp : ∀ t i j, (fun X => p X t i j) ∈ space K d (if t = b then 1 else 0))
    (u : List Bool) (i j : Fin d) :
    (fun X => (u.map (p X)).prod i j) ∈ space K d (u.count b) := by
  induction u generalizing i j with
  | nil => exact constant _
  | cons t w ih =>
    have h := matrixMul (f := fun X => p X t) (g := fun X => (w.map (p X)).prod)
      (hp t) ih i j
    rw [List.count_cons]
    cases t <;> cases b <;> simpa [Nat.add_comm] using h

theorem one_variable {A : Fin s → Mat K d} {B : Set (Mat K d)} (cover : Covers A m B)
    (u v : List Bool) (b : Bool)
    (eq : u.count b = v.count b) (pos : 0 < u.count b) (le : u.count b ≤ m)
    (p : Mat K d → Bool → Mat K d)
    (hp : ∀ t i j, (fun X => p X t i j) ∈ space K d (if t = b then 1 else 0))
    (tested : ∀ Y ∈ B, (u.map (p Y)).prod = (v.map (p Y)).prod)
    (X : Mat K d) (hx : X ∈ Subsemigroup.closure (Set.range A)) :
    (u.map (p X)).prod = (v.map (p X)).prod := by
  ext i j
  have h := word_entry b p hp v i j
  rw [← eq] at h
  have diff := (space K d _).sub_mem (word_entry b p hp u i j) h
  apply sub_eq_zero.mp
  exact lower_degree cover diff pos le (by intro Y hy; simp [tested Y hy]) X hx

theorem all_pairs {A : Fin s → Mat ℚ d} {B : Set (Mat ℚ d)} (cover : Covers A m B)
    (sub : B ⊆ Subsemigroup.closure (Set.range A)) (u v : List Bool)
    (degrees : ∀ b, u.count b = v.count b ∧ 0 < u.count b ∧ u.count b ≤ m) :
    Holds A u v ↔ ∀ x ∈ B, ∀ y ∈ B,
      (u.map (fun t => if t then y else x)).prod = (v.map (fun t => if t then y else x)).prod := by
  constructor
  · intro h x hx y hy
    exact h _ (by intro b; cases b; exact sub hx; exact sub hy)
  intro test p hp
  let q : Mat ℚ d → Mat ℚ d → Bool → Mat ℚ d := fun X Y i => if i then Y else X
  have h : (u.map (q (p false) (p true))).prod = (v.map (q (p false) (p true))).prod := by
    obtain ⟨e,f,l⟩ := degrees false
    apply one_variable cover u v false e f l (fun X => q X (p true)) _ _ _ (hp false)
    · intro t i j
      cases t
      · exact entry i j
      · exact constant _
    · intro X hx
      obtain ⟨a,b,c⟩ := degrees true
      apply one_variable cover u v true a b c (q X) _ (test X hx) _ (hp true)
      intro t i j
      cases t
      · exact constant _
      · exact entry i j
  rwa [show q (p false) (p true) = p by funext i; cases i <;> rfl] at h

#print axioms atZero
#print axioms dual_zero
#print axioms lower_degree
#print axioms word_entry
#print axioms one_variable
#print axioms all_pairs
end FastLaw.Hom
