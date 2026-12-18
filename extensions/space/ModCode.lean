import ModDecision

namespace FastLaw.TM
open WG.Tape WG.Gen
open Hom (Mat)

/-- Encode least nonnegative residue representatives as a grid of signed integers. -/
def zmcode {d q : ℕ} (w : ℕ) (X : Mat (ZMod q) d) : Bits :=
  mcode w (fun i j => ((X i j).val : ℤ))

theorem zmcode_length {d q : ℕ} (w : ℕ) (X : Mat (ZMod q) d) :
    (zmcode w X).length = d*(2*(d*(2*w+4))+2) :=
  grid_length _ _

theorem Fits.zmcode {ι : Type} {d w q b : ι → ℕ}
    (hw : Small b w) (hd : Small b d) (X : (i : ι) → Mat (ZMod (q i)) (d i)) :
    Fits b (fun i => FastLaw.TM.zmcode (w i) (X i)) :=
  Fits.grid hw hd (fun i j k => ((X i j k).val : ℤ))

#print axioms zmcode_length
#print axioms Fits.zmcode
end FastLaw.TM
