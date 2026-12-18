import SlimCompiler
import QuarticDispatch

namespace FastLaw.TM
open WG.Tape WG.Multi WG.Valid

/-- The space budget charges all input and visited cells.
The first halting clocks are bounded by two to that same budget. -/
def Quartic (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (C : ℕ) :=
  Motion.Facts p hw z b (C*fourth z) ∧
  ST.Facts p hw z b (C*fourth z) ∧ Accounted p hw z

theorem quartic_space :
    ∃ (p : Op) (hw : 1 < width p) (C : ℕ), 0 < C ∧ FiniteGuard p ∧ ST.Hardware p ∧
    ∀ z : Bits, ∃ b : Bool, Quartic p hw z b C ∧ (b = true ↔ Accepts z) := by
  obtain ⟨p,hw,C,pos,f,r⟩ := quartic_of_canonical Slim.canonical
  refine ⟨p,hw,C,pos,f,ST.hardware p,fun z => ?_⟩
  obtain ⟨b,m,t,h,e⟩ := r z
  exact ⟨b,⟨m,t,h⟩,e⟩

/-- The two specializations use the same machines on canonical and
malformed input. The canonical conclusion uses the journal predicate. -/
theorem rational_quartic :
    ∃ (p : Op) (hw : 1 < width p) (C : ℕ), 0 < C ∧ FiniteGuard p ∧ ST.Hardware p ∧
    (∀ z : Bits, ¬Legal z → Quartic p hw z false C) ∧
    (∀ d a : ℕ, ∀ A : Fin a → Hom.Mat ℚ d, 0 < d → 0 < a →
      Quartic p hw (WG.EndToEnd.inputBits d (WG.MachineC.input A)) (Hom.answer A) C ∧
      (Hom.answer A = true ↔ WG.Journal.Subexp A) ∧
      (Hom.answer A = false ↔ WG.Public.Free A)) := by
  obtain ⟨p,hw,K,k,f,g,r⟩ := quartic_space
  refine ⟨p,hw,K,k,f,g,?_,?_⟩
  · intro z bad
    obtain ⟨b,h,e⟩ := r z
    have v : b = false := Bool.eq_false_iff.mpr fun t => by
      obtain ⟨d,hd,a,ha,A,hz,_⟩ := e.mp t
      exact bad ⟨d,hd,a,ha,A,hz⟩
    exact v ▸ h
  intro d a A hd ha
  let i := Case.mk d a hd ha A
  obtain ⟨b,h,e⟩ := r i.bits
  have v : b = Hom.answer i.A := Bool.eq_iff_iff.mpr (e.trans (accepts_case i))
  rw [v] at h
  exact ⟨h,Task.journal i,(Hom.homogeneous _ hd ha).2.1⟩


#print fourth
#print Quartic
#print Slim.game
#print Slim.key
#print Slim.finishNode
#print Search.Game.Linear
#print Search.Game.nextCounter
#print Motion.Facts
#print ST.Facts
#print Accepts
#check quartic_space
#check rational_quartic
#print axioms WG.Rate.rateEquality
#print axioms WG.Public.matrix
#print axioms WG.Uniform.theoremC
#print axioms quartic_space
#print axioms rational_quartic
end FastLaw.TM
