import QuarticDispatch
import CounterCompile
import VBudget

namespace FastLaw.TM.Slim
open WG.Tape WG.Input

/-- The fixed validation, setup and expansion subprograms of a single
device. Their input and output contracts expose intermediate traces. -/
def Devices (c s p : Op) : Prop :=
  (∀ z, ∃ n, Runs c (init (digits z)) (init (WG.Valid.valid z :: digits z)) n) ∧
  (∀ i : Case, ∃ n, Runs s (init (digits i.bits))
    (init (digits (game.root (.inl i)) ++ [false])) n) ∧
  (∀ i : Case, ∃ W P, Search.Serves p W P (game.counterEdges i.budget (count i)))

def device (c s p : Op) :=
  Op.seq (.pop 1) (Dispatch.route c (Search.Game.setupOp s p))

#print Devices
#print device
#print axioms Devices
#print axioms device
end FastLaw.TM.Slim
