import CubicGain

namespace LawBound
open Finset

/-- Ordered coprime pairs in a square of positive integers. -/
def boxPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun a => Nat.Coprime a.1 a.2)

/-- Multiplicity of the product t in the coprime square. -/
def repCount (n t : ℕ) := ((boxPairs n).filter (fun a => a.1*a.2 = t)).card

#check boxPairs
#check repCount
#print axioms boxPairs
#print axioms repCount
end LawBound
