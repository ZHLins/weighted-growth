import DetectFree
import LocalTest

namespace FastLaw.TM.Projective
open LocalCut FastLaw.Hom
variable {a d r t : ℕ}

theorem scaled (c : Bool → ℚ) (p : Bool → Mat ℚ r) (w : List Bool) :
    (w.map (fun b => c b • p b)).prod = (w.map c).prod • (w.map p).prod := by
  induction w with
  | nil => simp
  | cons b w ih =>
    simp only [List.map_cons, List.prod_cons, ih, smul_mul_assoc, mul_smul_comm, mul_smul]
    exact smul_comm _ _ _

/-- No cancellation of the scalar is needed, even if it vanishes. -/
theorem forget (c : Bool → ℚ) (p : Bool → Mat ℚ r)
    (h : FreePair (fun b => c b • p b)) : FreePair p := by
  intro u v _ _ eq
  apply Detect.delimiter u v v u
  intro t
  apply (List.cons.inj (h ((t::u) ++ (t::v)) ((t::v) ++ (t::u)) (by simp) (by simp) ?_)).2
  simp only [List.map_append, List.prod_append, scaled, List.map_cons, List.prod_cons, eq,
    smul_mul_assoc, mul_smul_comm, ← mul_smul]
  rw [mul_comm ((v.map c).prod * c t)]

theorem product_mem (S : Subsemigroup (Mat ℚ r)) (G : Fin a → Mat ℚ r)
    (g : ∀ i, G i ∈ S) (H : Mat ℚ r) (h : H ∈ S) (w : List (Fin a)) :
    H * (w.map G).prod ∈ S := by
  induction w generalizing H with
  | nil => simpa
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    exact ih _ (S.mul_mem h (g i))

theorem exclude (F : List (Fin a) → Mat ℚ r)
    (G : Fin a → Mat ℚ r) (H : Mat ℚ r) (S : Subsemigroup (Mat ℚ r))
    (g : ∀ i, G i ∈ S) (h : H ∈ S)
    (nf : ∀ p, (∀ b : Bool, p b ∈ S) → ¬FreePair p)
    (model : ∀ w, ∃ c : ℚ, F w = c • (H * (w.map G).prod))
    (w : Bool → List (Fin a)) : ¬ FreePair (fun b => F (w b)) := by
  choose c eq using fun b => model (w b)
  rw [funext eq]
  exact fun f => nf _ (fun b => product_mem S G g H h (w b)) (forget c _ f)

/-- Different cuts may use different residual semigroups. -/
theorem prune (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    (cert : ∀ i, i ∉ B → ∃ (G : Fin a → Mat ℚ r) (H : Mat ℚ r)
      (S : Subsemigroup (Mat ℚ r)), (∀ j, G j ∈ S) ∧ H ∈ S ∧
      (∀ p, (∀ b : Bool, p b ∈ S) → ¬FreePair p) ∧
      (∀ w : List (Fin a), ∃ c : ℚ, R i * (w.map A).prod * C i = c • (H * (w.map G).prod))) :
    WG.Public.Free A ↔ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p := by
  refine ⟨fun free => ?_, retained_lift A B⟩
  rcases cut A B C R fac free with good | ⟨i, out, w, f⟩
  · exact good
  obtain ⟨G,H,S,g,h,nf,m⟩ := cert i out
  exact (exclude _ G H S g h nf m w f).elim

/-- Only actual observations are used for the converse. -/
theorem observed (A : Fin a → Mat ℚ d)
    (C : Matrix (Fin d) (Fin r) ℚ) (R : Matrix (Fin r) (Fin d) ℚ)
    (i : Fin a) (fac : A i = C * R) (obs : Fin t → List (Fin a))
    (f : WG.Public.Free (fun j => R * ((obs j).map A).prod * C)) : WG.Public.Free A := by
  obtain ⟨p, hp, fp⟩ := f
  have mem (b : Bool) : ∃ w : List (Fin a), p b = R * (w.map A).prod * C := by
    generalize hz : p b = z
    have h := hz ▸ hp b
    clear hz
    induction h using Subsemigroup.closure_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨obs j,rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u,rfl⟩ := hx
      obtain ⟨v,rfl⟩ := hy
      exact ⟨u ++ i::v, by simp [fac, Matrix.mul_assoc]⟩
  choose w eq using mem
  exact lift_free A C R i fac w (by rw [← funext eq]; exact fp)

#print axioms forget
#print axioms prune
#print axioms observed
end FastLaw.TM.Projective
