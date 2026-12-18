import RealBoundary

/- A single pair of affine maps with slope two separates all binary words,
   including the empty word, over any field of characteristic zero. -/
namespace Constants
open Matrix
noncomputable section

def binaryCode (w : List Bool) : ℕ :=
  w.foldr (fun b y => 2 * y + (if b then 1 else 0)) 1

theorem binary_nil : binaryCode [] = 1 := rfl
theorem binary_cons (b : Bool) (w : List Bool) :
    binaryCode (b::w) = 2 * binaryCode w + (if b then 1 else 0) := rfl

theorem binaryCode_pos (w : List Bool) : 0 < binaryCode w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [binary_cons]; omega

theorem binaryCode_injective : Function.Injective binaryCode := by
  intro u
  induction u with
  | nil =>
    rintro (_ | ⟨b,v⟩) h
    · rfl
    · have := binaryCode_pos v
      simp only [binary_nil,binary_cons] at h
      omega
  | cons a u ih =>
    rintro (_ | ⟨b,v⟩) h
    · have := binaryCode_pos u
      simp only [binary_nil,binary_cons] at h
      omega
    · simp only [binary_cons] at h
      have eq : a = b := by cases a <;> cases b <;> simp at * <;> omega
      subst b
      rw [ih (show binaryCode u = binaryCode v by omega)]

/-- The affine maps x ↦ 2x and x ↦ 2x + 1. -/
def doubleLetter (K : Type) [Field K] (b : Bool) : Square K 2 :=
  !![2, if b then 1 else 0; 0, 1]

/-- Evaluation at 1 records the bits with a final sentinel bit. -/
theorem doubleLetter_code (K : Type) [Field K] (w : List Bool) :
    let M := (w.map (doubleLetter K)).prod
    M 1 0 = 0 ∧ M 1 1 = 1 ∧ M 0 0 + M 0 1 = (binaryCode w : K) := by
  induction w with
  | nil => simp [binary_nil]
  | cons b w ih =>
    obtain ⟨h₀,h₁,h⟩ := ih
    rw [List.map_cons, List.prod_cons]
    dsimp only
    rw [binary_cons,Nat.cast_add,Nat.cast_mul,← h]
    cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, doubleLetter, h₀, h₁] <;> ring

theorem char_zero_free (K : Type) [Field K] [CharZero K] {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : Bool → Square K d, (∀ i, IsUnit (p i)) ∧
      Function.Injective (fun w : List Bool => (w.map p).prod) := by
  have unit (b : Bool) : IsUnit (doubleLetter K b) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [doubleLetter, Matrix.det_fin_two]
  obtain ⟨f,inj⟩ := pad K hd
  refine ⟨f ∘ doubleLetter K,fun i => (unit i).map f,?_⟩
  intro u v h
  have eq : (u.map (doubleLetter K)).prod = (v.map (doubleLetter K)).prod := by
    apply inj
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    exact h
  apply binaryCode_injective
  apply Nat.cast_injective (R := K)
  rw [← (doubleLetter_code K u).2.2, ← (doubleLetter_code K v).2.2, eq]

theorem real_free {d : ℕ} (hd : 2 ≤ d) :
    ∃ p : Bool → Square ℝ d, (∀ i, IsUnit (p i)) ∧
      Function.Injective (fun w : List Bool => (w.map p).prod) :=
  char_zero_free ℝ hd

#check binaryCode_injective
#print axioms doubleLetter_code
#print axioms char_zero_free
#print axioms real_free
end
end Constants
