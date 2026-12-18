import ProjectiveSpan
namespace FastLaw.TM.Compressed
open FastLaw.Hom Detect Module
noncomputable section
variable {a d r : ℕ} (A : Fin a → Mat ℚ d) (E G : Fin a → Mat ℚ r)
  (C : Rect ℚ d r) (R : Rect ℚ r d) (H T : Mat ℚ r)

def step (j : Fin a) : Module.End ℚ (Rect ℚ r d) where
  toFun X := E j * X * A j
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

def output (o : Fin r) : Rect ℚ r d →ₗ[ℚ] Mat ℚ r where
  toFun X := X*C - (X*C) o o • (1 : Mat ℚ r)
  map_add' X Y := by
    rw [Matrix.add_mul, Matrix.add_apply, add_smul]
    abel
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.smul_mul, Matrix.smul_apply, smul_sub]
    simp only [smul_eq_mul, mul_smul]

def orbit (w : List (Fin a)) := Stable.action (step A E) w (T * R)

theorem factor (he : ∀ j, G j * E j = 1) (ht : H * T = 1) (w : List (Fin a)) :
    (H * (w.map G).prod) * orbit A E R T w = R * (w.map A).prod := by
  induction w using List.reverseRecOn with
  | nil =>
    change (H * (1 : Mat ℚ r)) * (T * R) = R * 1
    rw [Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, ht, Matrix.one_mul]
  | append_singleton w j ih =>
    have e : orbit A E R T (w ++ [j]) = E j * orbit A E R T w * A j := by
      unfold orbit
      rw [Stable.action_append]
      rfl
    rw [e, List.map_append, List.map_append, List.prod_append, List.prod_append,
      List.map_singleton, List.map_singleton, List.prod_singleton, List.prod_singleton]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (G j) (E j), he, Matrix.mul_one, ih]

theorem finite (o : Fin r)
    (test : ∀ w : List (Fin a), w.length ≤ finrank ℚ (Rect ℚ r d) →
       output C o (orbit A E R T w) = 0) (w : List (Fin a)) :
    output C o (orbit A E R T w) = 0 := by
  have h : T * R ∈ Stable.cut (step A E) (output C o) (finrank ℚ (Rect ℚ r d)) :=
    (Stable.mem_cut _ _).mpr test
  rw [← Stable.finite] at h
  exact (Stable.mem_silent _ _).mp h w

/-- The same test applies to one block of a larger cut. -/
theorem model (o : Fin r) (he : ∀ j, G j * E j = 1) (ht : H * T = 1)
    (test : ∀ w : List (Fin a), w.length ≤ finrank ℚ (Rect ℚ r d) →
       output C o (orbit A E R T w) = 0) (w : List (Fin a)) :
    ∃ c : ℚ, R * (w.map A).prod * C = c • (H * (w.map G).prod) := by
  have h := finite A E C R T o test w
  change orbit A E R T w * C - (orbit A E R T w * C) o o • (1 : Mat ℚ r) = 0 at h
  refine ⟨(orbit A E R T w * C) o o, ?_⟩
  rw [← factor A E G R H T he ht w, Matrix.mul_assoc, sub_eq_zero.mp h,
    Matrix.mul_smul, Matrix.mul_one]
  simp

theorem exclude (o : Fin r) (he : ∀ j, G j * E j = 1) (ht : H * T = 1)
    (test : ∀ w : List (Fin a), w.length ≤ finrank ℚ (Rect ℚ r d) →
       output C o (orbit A E R T w) = 0)
    (S : Subsemigroup (Mat ℚ r)) (g : ∀ i, G i ∈ S) (h : H ∈ S)
    (nf : ∀ p, (∀ b : Bool, p b ∈ S) → ¬LocalCut.FreePair p)
    (w : Bool → List (Fin a)) : ¬LocalCut.FreePair (fun b => R * ((w b).map A).prod * C) :=
  Projective.exclude (fun v => R * (v.map A).prod * C) G H S g h nf
    (model A E G C R H T o he ht test) w

#print axioms model
#print axioms exclude
end
end FastLaw.TM.Compressed
