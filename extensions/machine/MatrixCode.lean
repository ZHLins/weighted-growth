import GridTape
import GramInputs

namespace FastLaw.TM
open WG.Tape

def mcode {d : ℕ} (w : ℕ) (M : Hom.Mat ℤ d) : Bits :=
  gridCode w (fun i j => M i j)

def rcode {d : ℕ} (w : ℕ) (M : Hom.Mat ℚ d) : Bits :=
  mcode w (WG.Height.numerator M)

theorem rcode_length {d : ℕ} (w : ℕ) (M : Hom.Mat ℚ d) :
    (rcode w M).length = d*(2*(d*(2*w+4))+2) :=
  grid_length _ _

#print axioms rcode_length
end FastLaw.TM
