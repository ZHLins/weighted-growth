import LocalTest
import CutCover

namespace FastLaw.TM.LocalCut
open FastLaw.Hom
variable {d a r : ℕ}

/-- A single list of test matrices serves every discarded generator.
The two arguments of each test vary independently, including the empty
middle word. The retained generators need a separate test. -/
theorem finite_test
    (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (hr : 0 < r) :
    WG.Public.Free A ↔
      (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
        ∃ i, i ∉ B ∧ ∃ X ∈ probes A r, ∃ Y ∈ probes A r,
          Fails (sliced (R i) (C i) X Y) := by
  rw [free_iff_test A B C R fac hr]
  apply or_congr_right
  constructor
  · rintro ⟨i,hi,w,f⟩
    refine ⟨i,hi,?_⟩
    by_contra! none
    apply f
    apply slice_law (A:=A) hr
    intro X hx Y hy
    exact not_not.mp (none X hx Y hy)
  rintro ⟨i,hi,X,hx,Y,hy,f⟩
  obtain ⟨u,_,eu⟩ := (probe_spec A r).2.1 X hx
  obtain ⟨v,_,ev⟩ := (probe_spec A r).2.1 Y hy
  let w : Bool → List (Fin a) := fun b => if b then v else u
  have e : (fun b => R i * ((w b).map A).prod * C i) = sliced (R i) (C i) X Y := by
    funext b
    cases b <;> simp [sliced,w,eu,ev]
  exact ⟨i,hi,w,by rwa [e]⟩

theorem size (A : Fin a → Mat ℚ d) (r : ℕ) :
    (probes A r).length ≤ (d*d + degree r)^(degree r) + 1 := by
  refine (probe_spec A r).1.trans (Nat.succ_le_succ ?_)
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

theorem growth_test
    (A : Fin a → Mat ℚ d) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (hr : 0 < r)
    (hd : 0 < d) (ha : 0 < a) :
    WG.Journal.Subexp A ↔
      (¬ ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∧
        ∀ i, i ∉ B → ∀ X ∈ probes A r, ∀ Y ∈ probes A r,
          ¬ Fails (sliced (R i) (C i) X Y) := by
  let j := Case.mk d a hd ha A
  have sub : WG.Journal.Subexp A ↔ ¬ WG.Public.Free A := by
    rw [← Task.journal j, ← (homogeneous A hd ha).2.1]
    change answer A = true ↔ ¬ answer A = false
    cases answer A <;> simp
  rw [sub,finite_test A B C R fac hr]
  simp only [not_or,not_exists,not_and]

#print probes
#check growth_test
#print axioms finite_test
#print axioms size
#print axioms growth_test
end FastLaw.TM.LocalCut
