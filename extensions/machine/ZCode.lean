import BinTape

namespace FastLaw.TM
open WG.Tape
open WG.Bin (val)

/-- One sign bit, followed by w low bits of the magnitude. The sign is
that of the actual integer, even when its magnitude overflows. -/
def zcode (w : ℕ) (z : ℤ) : Bits := decide (z < 0) :: fixed w z.natAbs

@[simp] theorem zcode_length (w : ℕ) (z : ℤ) : (zcode w z).length = w+1 := by
  simp [zcode]

@[simp] theorem zcode_zero (w : ℕ) : zcode w 0 = false :: List.replicate w false := by
  simp [zcode, fixed_zero]

theorem zcode_injective {w : ℕ} {z y : ℤ}
    (hz : z.natAbs < 2^w) (hy : y.natAbs < 2^w) :
    zcode w z = zcode w y ↔ z = y := by
  refine ⟨fun h => ?_, congrArg (zcode w)⟩
  obtain ⟨sg, ab⟩ := List.cons.inj h
  have eq := congrArg val ab
  rw [fixed_exact hz, fixed_exact hy] at eq
  have e : z < 0 ↔ y < 0 := by simpa using congrArg (· = true) sg
  omega

variable {ι : Type} {b w : ι → ℕ} {x : ι → Bits} {z : ι → ℤ}

theorem F.zsign (a : F b x (fun i => zcode (w i) (z i))) :
    F b x (fun i => [decide (z i < 0)]) := a.head

theorem F.zabs (a : F b x (fun i => zcode (w i) (z i))) :
    F b x (fun i => fixed (w i) (z i).natAbs) := a.tail

#print axioms zcode_length
#print axioms zcode_zero
#print axioms zcode_injective
#print axioms F.zsign
#print axioms F.zabs
end FastLaw.TM
