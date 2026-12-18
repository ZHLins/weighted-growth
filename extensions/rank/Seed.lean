import Bridge

namespace FastLaw.TM.Seed
open FastLaw.Hom Module
variable {d s L N : ℕ} (A : Fin s → Mat ℚ d) (Z : Mat ℚ d)

def near (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (n : ℕ) : Set (Mat ℚ d) :=
  {X | ∃ w : List (Fin s), w.length ≤ n ∧ Z * (w.map A).prod = X}

def Spans (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (m : ℕ) (B : List (Mat ℚ d)) : Prop :=
  ∀ w : List (Fin s), sample m (Z * (w.map A).prod) ∈ Submodule.span ℚ (sample m '' {Y | Y ∈ B})

def Pending (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (L : ℕ) (B Q : List (Mat ℚ d)) : Prop :=
  ∀ X, (X = Z ∨ ∃ Y ∈ B, X ∈ children A Y) →
    X ∈ Q ∨ lift L X ∈ pool L B

theorem skip {B Q : List (Mat ℚ d)} {X : Mat ℚ d}
    (r : Pending A Z L B (X::Q)) (h : lift L X ∈ pool L B) :
    Pending A Z L B Q := by
  intro Y hy
  rcases r Y hy with m | a
  · rcases List.mem_cons.mp m with rfl | m'
    · exact .inr h
    · exact .inl m'
  exact .inr a

theorem keep {B Q : List (Mat ℚ d)} {X : Mat ℚ d}
    (r : Pending A Z L B (X::Q)) :
    Pending A Z L (X::B) (children A X ++ Q) := by
  intro Y hy
  by_cases m : Y ∈ children A X
  · exact .inl (List.mem_append.mpr (.inl m))
  have old : Y = Z ∨ ∃ Z ∈ B, Y ∈ children A Z := by
    rcases hy with h | ⟨Z,hz,e⟩
    · exact .inl h
    rcases List.mem_cons.mp hz with rfl | h
    · contradiction
    exact .inr ⟨Z,h,e⟩
  rcases r Y old with mem | a
  · rcases List.mem_cons.mp mem with rfl | h
    · exact .inr (poolSelf _ _ _)
    · exact .inl (List.mem_append.mpr (.inr h))
  exact .inr (poolMono L B X a)

theorem close {B : List (Mat ℚ d)} (r : Pending A Z L B []) : Spans A Z L B := by
  let W := Submodule.span ℚ (sample L '' {Y | Y ∈ B})
  have start : sample L Z ∈ W :=
    sampleFromLift _ _ ((r _ (.inl rfl)).resolve_left (by simp))
  have step : ∀ i F, F ∈ W → (pull L (A i)).dualMap F ∈ W := by
    intro i F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨X,hX,rfl⟩ := h
      exact sampleFromLift B (X * A i)
        ((r _ (.inr ⟨X,hX,List.mem_ofFn.mpr ⟨i,rfl⟩⟩)).resolve_left (by simp))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a
  have aux (w : List (Fin s)) (X : Mat ℚ d) (hX : sample L X ∈ W) :
      sample L (X * (w.map A).prod) ∈ W := by
    induction w generalizing X with
    | nil => simpa using hX
    | cons i w ih =>
      simp only [List.map_cons,List.prod_cons,← mul_assoc]
      exact ih _ (step i _ hX)
  exact fun w => aux w Z start

theorem widen {X : Mat ℚ d} {k k' : ℕ} (h : X ∈ near A Z k) (le : k ≤ k') :
    X ∈ near A Z k' := by
  obtain ⟨w,len,rfl⟩ := h
  exact ⟨w,len.trans le,rfl⟩

theorem child {X : Mat ℚ d} {k : ℕ} (h : X ∈ near A Z k)
    (Y : Mat ℚ d) (m : Y ∈ children A X) : Y ∈ near A Z (k+1) := by
  obtain ⟨w,len,rfl⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact ⟨w++[i],by simpa using len,by simp [mul_assoc]⟩

variable {A Z}

def Cap (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (L N : ℕ) : Prop :=
  ∀ B : List (Mat ℚ d), (∀ X ∈ B, ∃ w : List (Fin s), Z * (w.map A).prod = X) →
    finrank ℚ (pool L B) ≤ N

theorem reach {X : Mat ℚ d} {k : ℕ} (hx : X ∈ near A Z k) :
    ∃ w : List (Fin s), Z * (w.map A).prod = X := by
  obtain ⟨w,_,e⟩ := hx
  exact ⟨w,e⟩

def Good (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (L N : ℕ) (B : List (Mat ℚ d)) : Prop :=
  B.length ≤ N ∧ (∀ X ∈ B, X ∈ near A Z (N)) ∧
    Spans A Z L B

theorem Cap.finish (cap : Cap A Z L N) {B : List (Mat ℚ d)}
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ near A Z B.length) (r : Pending A Z L B []) : Good A Z L N B := by
  have hb := len.trans (cap B fun _ h => reach (shortB _ h))
  exact ⟨hb,fun Y hY => widen A Z (shortB Y hY) hb, close A Z r⟩

theorem Cap.run (cap : Cap A Z L N) (test : List (Mat ℚ d) → Mat ℚ d → Bool)
    (correct : ∀ xs y, xs.length ≤ finrank ℚ (pool L xs) → (test xs y = true ↔ lift L y ∈ pool L xs))
    (k : ℕ) (B Q : List (Mat ℚ d))
    (fuel : Q.length + (N - finrank ℚ (pool L B))*s ≤ k)
    (len : B.length ≤ finrank ℚ (pool L B))
    (shortB : ∀ Y ∈ B, Y ∈ near A Z B.length)
    (shortQ : ∀ Y ∈ Q, Y ∈ near A Z (B.length + 1))
    (r : Pending A Z L B Q) :
    Good A Z L N (run A L test k B Q) := by
  induction k generalizing B Q with
  | zero =>
    have q0 : Q.length = 0 := by omega
    have q := List.length_eq_zero_iff.mp q0
    subst Q
    exact cap.finish len shortB r
  | succ k ih =>
    cases Q with
    | nil => exact cap.finish len shortB r
    | cons X Q =>
      rw [run_cons]
      split
      next h =>
        rw [List.length_cons] at fuel
        exact ih B Q (by omega) len shortB
          (fun Y hY => shortQ Y (List.mem_cons_of_mem _ hY))
          (skip A Z r ((correct _ _ len).mp h))
      next h =>
        have new : lift L X ∉ pool L B := fun t => h ((correct _ _ len).mpr t)
        have grow := poolGrowth B X new
        have last : finrank ℚ (pool L (X::B)) ≤ N := by
          apply cap
          intro Y hY
          rcases List.mem_cons.mp hY with rfl|old
          · exact reach (shortQ _ List.mem_cons_self)
          exact reach (shortB _ old)
        have hx := shortQ X List.mem_cons_self
        refine ih _ _ (fuelInsert A Q X fuel grow last) ?_ ?_ ?_ (keep A Z r)
        · rw [List.length_cons]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt len grow)
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_cons.mp hY with rfl | old
          · exact hx
          exact widen A Z (shortB _ old) (Nat.le_succ _)
        · intro Y hY
          rw [List.length_cons]
          rcases List.mem_append.mp hY with head|tail
          · exact child A Z hx Y head
          exact widen A Z (shortQ _ (List.mem_cons_of_mem _ tail)) (Nat.le_succ _)

def probes (A : Fin s → Mat ℚ d) (Z : Mat ℚ d) (L N : ℕ) :=
  Hom.run A L (reject L) (1+N*s) [] [Z]

theorem Cap.start (h : Cap A Z L N) :
    Good A Z L N (probes A Z L N) := by
  apply h.run _ (reject_iff _)
  · rw [List.length_singleton]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  · exact Nat.zero_le _
  · simp
  · intro Y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨[],by simp,by simp⟩
  · rintro X (rfl|⟨Y,h,_⟩)
    · exact .inl List.mem_cons_self
    · simp at h

#print axioms close
#print axioms Cap.run
#print axioms Cap.start
end FastLaw.TM.Seed
