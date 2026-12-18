import WalkTimeDeep
import CounterProof
import QuarticSpace

namespace FastLaw.TM
open WG.Tape WG.Multi Slim

/-- One pair of fixed transition tables for both bounds. The lower
bounds concern this program, including its precise choice of enumeration
and its treatment of repeated subproblems. -/
theorem quartic_and_time :
    ∃ (q : Op) (hw : 1 < width q) (C : ℕ), 0 < C ∧ FiniteGuard q ∧ ST.Hardware q ∧
    (∀ z : Bits, ∃ b : Bool, Quartic q hw z b C ∧ (b = true ↔ Accepts z)) ∧
    (∀ i : Case, Hom.answer i.A = true → Lower q hw i.bits (2^i.bits.length)) ∧
    (∀ i : Case, 2 ≤ i.d → Hom.answer i.A = true → Lower q hw i.bits (2^(288*i.d^8))) ∧
    (∀ d : ℕ, ∀ hd : 2 ≤ d, let z := (zeroCase d (by omega)).bits
      Lower q hw z (2^(fourth z/676))) ∧
    (∀ a K d : ℕ, ∀ hd : 0 < d, max a.size K ≤ d → let z := (zeroCase d hd).bits
      Lower q hw z (a*(z.length+1)^K)) := by
  obtain ⟨c,s,p,h,hw,C,pos,f,r⟩ := Slim.realize Slim.compiler
  refine ⟨device c s p,hw,C,pos,f,ST.hardware _,?_,h.input_lower hw,h.eighth hw,
    h.fourth_lower hw,h.no_poly hw⟩
  intro z
  obtain ⟨b,m,t,u,e⟩ := r z
  exact ⟨b,⟨m,t,u⟩,e⟩

#check quartic_and_time
#print axioms quartic_and_time
end FastLaw.TM
