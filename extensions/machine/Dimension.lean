import Front
import Choose
import Length

namespace FastLaw.TM.Case
open WG.Tape WG.Gen

theorem decode : F credit bits unary := by
  have q : F credit bits (fun i => duo (WG.Bin.digits i.d) i.body) := F.refl fits_bits
  have h : F credit (fun i => WG.Bin.digits i.d) (fun i => un i.d) :=
    ⟨q.fst.dst, Dim.decode, _, ((Small.num credit 249).mul small_d).add (Small.num credit 11),
      fun i => Dim.decode_pass i.d⟩
  exact (q.fst.trans h).pair q.snd

theorem dimBits : F credit bits (fun i => un i.d) := decode.trans dim

def magnitude (i : Case) := i.bits.length*(i.d*i.d+1)+1
def precision (i : Case) := Hom.width i.d i.magnitude

theorem cap : F credit bits (fun i => un (Hom.capacity i.d)) :=
  dimBits.capacity (decode.trans degree) hd small_N

theorem mag : F credit bits (fun i => un i.magnitude) := by
  have one := F.const fits_bits (un 1)
  exact (((F.refl fits_bits).length.mul ((dimBits.mul dimBits).add (n:=fun _ => 1) one)).add
    (n:=fun _ => 1) one)

theorem prec : F credit bits (fun i => un i.precision) := by
  have cube : F credit bits (fun i => un (i.d^3)) :=
    ((dimBits.mul dimBits).mul dimBits).congr fun i => by simp [pow_succ]
  have exp := (F.const fits_bits (un 40)).mul (m:=fun _ => 40) cube
  have base := (F.const fits_bits (un 2)).pow (m:=fun _ => 2) exp (small_exp 40)
  exact base.mul (mag.add (n:=fun _ => 1) (F.const fits_bits (un 1)))

theorem small_precision : Small credit precision := prec.dst.number

#print axioms decode
#print axioms cap
#print axioms mag
#print axioms prec
end FastLaw.TM.Case
