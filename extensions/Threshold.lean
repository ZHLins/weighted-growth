import RealBoundary
import RealTwo

namespace Constants
variable {d : ℕ}

def HasCommonLaw (K : Type) [Field K] (d : ℕ) : Prop :=
  ∃ u v : List Bool, u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧ Common K d u v

theorem real_dimension (hd : 0 < d) :
    (Local ℝ d ↔ d ≤ 2) ∧ (Positive ℝ d ↔ d ≤ 2) ∧
    (HasCommonLaw ℝ d ↔ d ≤ 2) := by
  have l : Local ℝ d ↔ d ≤ 2 := by
    refine ⟨fun h => ?_, fun le => smaller le real_two⟩
    by_contra bad
    exact (real_failure (by omega : 3 ≤ d)).1 h
  refine ⟨l,(fixed_dimension ℝ hd).symm.trans l,?_,?_⟩
  · rintro ⟨u,v,_,_,ne,law⟩
    by_contra bad
    exact ne (real_no_law (by omega) law)
  · intro le
    have : d = 1 ∨ d = 2 := by omega
    rcases this with rfl | rfl
    · refine ⟨[false,true],[true,false],by decide,by decide,by decide,?_⟩
      intro s hs A sub p mem
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      ext i j
      fin_cases i
      fin_cases j
      simp [Matrix.mul_apply,mul_comm]
    · exact ⟨WG.Eight.lhs, WG.Eight.rhs, WG.Eight.words.1, WG.Eight.words.2.1,
        WG.Eight.words.2.2.1, WG.Eight.universal (RingHom.id ℝ)⟩

theorem subreal_positive_two {K : Type} [Field K] (f : K →+* ℝ) : Positive K 2 :=
  (fixed_dimension K (by decide)).mp (subreal_two f)

#print HasCommonLaw
#check real_dimension
#print axioms real_dimension
#print axioms subreal_positive_two
end Constants
