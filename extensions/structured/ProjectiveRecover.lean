import ProjectiveSpan
namespace FastLaw.TM.Projective
open FastLaw.Hom
variable {a r : ℕ}

/-- When the next output is nonzero the quotient is forced projectively. -/
theorem ratio {U V X L G : Mat ℚ r} {c b : ℚ} (unit : IsUnit U) (nz : V ≠ 0)
    (old : U = c • X) (next : V = b • (X * G)) (obs : U * L = V) :
    ∃ z : ℚ, G = z • L := by
  have nb : b ≠ 0 := fun e => nz (by rw [next, e, zero_smul])
  refine ⟨c / b, ?_⟩
  apply unit.mul_left_cancel
  rw [mul_smul_comm, obs, next, ← mul_smul, div_mul_cancel₀ _ nb, old, smul_mul_assoc]

theorem rescale (G L : Fin a → Mat ℚ r) (k : Fin a → ℚ)
    (e : ∀ j, G j = k j • L j) (w : List (Fin a)) :
    (w.map G).prod = (w.map k).prod • (w.map L).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, e, ih, List.map_cons, List.prod_cons,
        List.map_cons, List.prod_cons, smul_mul_assoc, mul_smul_comm, mul_smul]

/-- Recovery is complete on the overlap promise, with the same initial H. -/
theorem recover (F : List (Fin a) → Mat ℚ r) (G L : Fin a → Mat ℚ r) (H : Mat ℚ r)
    (model : ∀ w, ∃ c : ℚ, F w = c • (H * (w.map G).prod))
    (obs : ∀ j, ∃ w, IsUnit (F w) ∧ F (w ++ [j]) ≠ 0 ∧ F w * L j = F (w ++ [j])) :
    ∀ w, ∃ c : ℚ, F w = c • (H * (w.map L).prod) := by
  have letters (j : Fin a) : ∃ z : ℚ, G j = z • L j := by
    obtain ⟨w,h,n,e⟩ := obs j
    obtain ⟨c,old⟩ := model w
    obtain ⟨b,next⟩ := model (w ++ [j])
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ← Matrix.mul_assoc] at next
    exact ratio h n old next e
  choose k e using letters
  intro w
  obtain ⟨c,h⟩ := model w
  exact ⟨c * (w.map k).prod, by rw [h,rescale G L k e, mul_smul_comm, mul_smul]⟩

#print axioms recover
end FastLaw.TM.Projective
