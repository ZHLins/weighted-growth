import SearchCompiler
import HWTime

namespace FastLaw.TM
open WG.Tape WG.Multi WG.EndToEnd WG.MachineC

/-- The clock and workspace are bounds on the same deterministic computation.
The stack program, hence the table and its number of tapes, precedes all inputs. -/
theorem multi_space :
    ∃ (p : Op) (hw : 1 < width p) (K : ℕ), 0 < K ∧ FiniteGuard p ∧
    ∀ z : Bits, ∃ b : Bool, Motion.Facts p hw z b ((z.length+2)^K) ∧
      (b = true ↔ Accepts z) := by
  obtain ⟨v,k,_,h⟩ := Search.all_strings
  choose y r ok using h
  obtain ⟨p,hw,K,hK,g,run⟩ := Motion.uniform_facts (x:=id) (y:=y)
    (P:=fun z => (z.length+2)^k) ⟨k,fun _ => le_rfl⟩ r
  exact ⟨p,hw,K,hK,g,fun z => ⟨y z,run z,ok z⟩⟩

#print Motion.Safe
#print Motion.used
#print Motion.Cells
#print Search.game
#print Search.key
#print Search.finishNode
#print Search.Game.Machine
#print Search.Game.expand
#print Accepts
#check multi_space
#print axioms Search.all_strings
#print axioms multi_space
end FastLaw.TM
