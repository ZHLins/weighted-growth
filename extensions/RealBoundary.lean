import FieldCriterion
import FiniteBalls
import AffineReal

namespace Constants
open Matrix WG.Hull
universe v
variable {K F : Type} [Field K] [Field F] {n d : ℕ}

/-- A failure propagates to higher dimensions by adding identity blocks. -/
theorem smaller (le : n ≤ d) (h : Local K d) : Local K n := by
  intro H loc
  by_contra bad
  obtain ⟨f,inj⟩ := pad K le
  let g : GL (Fin n) K →* GL (Fin d) K := Units.map f
  have gi : Function.Injective g := by
    intro x y e
    exact Units.ext (inj (congrArg Units.val e))
  have contra := transfer_failure (g.comp H.subtype)
    (gi.comp H.subtype_injective) ⟨loc,bad⟩
  exact contra.2 (h _ contra.1)

/-- The positive-characteristic criterion is exact separately in every
    dimension at least two. The base F can be the prime field. -/
theorem exact_dimension [Finite F] [Algebra F K] (hd : 2 ≤ d) :
    (Set.Finite {x : K | IsAlgebraic F x} ↔ Local K d) ∧
    (Set.Finite {x : K | IsAlgebraic F x} ↔ Positive K d) := by
  have iff : Set.Finite {x : K | IsAlgebraic F x} ↔ Local K d :=
    ⟨fun c => local_of_bounds (finite_constants c) d,
     fun h => constants_of_torsion (roots_of_local_two (smaller hd h))⟩
  exact ⟨iff,iff.trans (fixed_dimension K (by omega))⟩

theorem real_balls (hd : 3 ≤ d) {S : Set (List Bool)} (hs : S.Finite) :
    FreeOn ℝ d S :=
  finite_balls (by omega) hd complex_torsion_infinite affineReal affineReal_injective hs

theorem finite_list_ball (n : ℕ) : {w : List Bool | w.length ≤ n}.Finite := by
  induction n with
  | zero =>
    apply (Set.finite_singleton ([] : List Bool)).subset
    intro w hw
    simpa using hw
  | succ n ih =>
    apply (((Set.finite_singleton ([] : List Bool)).union
      (ih.image (List.cons false))).union (ih.image (List.cons true))).subset
    rintro (_ | ⟨b,w⟩) h
    · exact Or.inl (Or.inl rfl)
    · have le : w.length ≤ n := Nat.le_of_succ_le_succ h
      cases b
      · exact Or.inl (Or.inr ⟨w,le,rfl⟩)
      · exact Or.inr ⟨w,le,rfl⟩

theorem real_prefix (hd : 3 ≤ d) (n : ℕ) :
    ∃ p : Bool → Square ℝ d, (∀ i, IsUnit (p i)) ∧ WG.Journal.Subexp (two p) ∧
      ∀ u v : List Bool, u.length ≤ n → v.length ≤ n →
        (u.map p).prod = (v.map p).prod → u = v := by
  obtain ⟨p,unit,slow,inj⟩ := real_balls hd (finite_list_ball n)
  exact ⟨p,unit,slow,fun _ _ hu hv => inj hu hv⟩

/-- Arbitrary variable sets, and all dimensions from three on. -/
theorem real_no_law (hd : 3 ≤ d) {ι : Type v} {u v : List ι}
    (h : Common ℝ d u v) : u = v :=
  trivial_of_free_on (fun _ hs => real_balls hd hs) h

theorem real_threshold :
    IsLeast (WG.Eight.lawLengths.{0,v} ℝ) 8 ∧
    (∀ d, 3 ≤ d → ∀ (ι : Type v) (u v : List ι), Common ℝ d u v → u = v) :=
  ⟨WG.Eight.shortest (RingHom.id ℝ),fun _ hd _ _ _ => real_no_law hd⟩

theorem real_failure (hd : 3 ≤ d) : ¬ Local ℝ d ∧ ¬ Positive ℝ d := by
  have fail : ¬ Local ℝ 3 := by
    intro h
    have e := transfer_failure affineRealGL affineRealGL_injective
      ⟨local_affine,affine_nonvirtual complex_torsion_infinite⟩
    exact e.2 (h _ e.1)
  have b : ¬ Local ℝ d := fun l => fail (smaller hd l)
  exact ⟨b, fun h => b ((fixed_dimension ℝ (by omega)).mpr h)⟩

#check exact_dimension
#check real_prefix
#check real_threshold
#check real_failure
#print axioms smaller
#print axioms exact_dimension
#print axioms real_prefix
#print axioms real_no_law
#print axioms real_threshold
#print axioms real_failure
end Constants
