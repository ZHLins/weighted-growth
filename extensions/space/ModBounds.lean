import LeafTape
import ModDecode

namespace FastLaw.TM.Case
open WG.Tape WG.Gen

def slots (i : Case) := 24*i.d^3 + i.pay + 3
def roomBits (i : Case) := 2*i.slots + i.d + i.magnitude + 8

/-- Unused candidates map to two, a modulus already in the search range. -/
def modulus (i : Case) (v : Bits) :=
  if 2 ≤ WG.Bin.val v ∧ WG.Bin.val v ≤ Residue.limit i then WG.Bin.val v else 2

theorem width_ok (i : Case) (q : ℕ) (h : q ≤ Residue.limit i) :
    q.size + q.size + i.d.size + 4 ≤ i.roomBits := by
  have a : q.size ≤ i.slots := Residue.modulus_size i h
  have b : i.d.size ≤ i.d := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold roomBits
  omega

theorem mag_ok (i : Case) : i.magnitude + 2 ≤ i.roomBits := by
  unfold roomBits
  omega

theorem mod_lower (i : Case) (v : Bits) : 2 ≤ i.modulus v := by
  unfold modulus
  split <;> omega

theorem mod_upper (i : Case) (v : Bits) : i.modulus v ≤ Residue.limit i := by
  have : 2 ≤ Residue.limit i := by unfold Residue.limit; omega
  unfold modulus
  split <;> omega

theorem mod_onto (i : Case) (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ Residue.limit i) :
    ∃ v : Bits, v.length = i.slots ∧ i.modulus v = q := by
  have size : q.size ≤ i.slots := Residue.modulus_size i hi
  refine ⟨fixed i.slots q,fixed_length _ _,?_⟩
  rw [modulus,fixed_exact (Nat.size_le.mp size),ite_eq_left ⟨lo,hi⟩]

theorem paySlots : F pay bits (fun i => un i.slots) := by
  have cube := (payDim.mul payDim).mul payDim
  have scale := F.const payFits (un 24)
  have three := F.const payFits (un 3)
  refine ((((F.mul (m:=fun _ => 24) scale cube).add (F.refl payFits).length).add
    (n:=fun _ => 3) three)).congr fun i => ?_
  simp only [slots,pay,pow_succ,pow_zero,one_mul]

theorem payRoom : F pay bits (fun i => un i.roomBits) := by
  have twice := F.mul (m:=fun _ => 2) (F.const payFits (un 2)) paySlots
  exact (((twice.add payDim).add payMag).add (n:=fun _ => 8) (F.const payFits (un 8)))

#print axioms width_ok
#print axioms mag_ok
#print axioms mod_lower
#print axioms mod_upper
#print axioms mod_onto
#print axioms paySlots
#print axioms payRoom
end FastLaw.TM.Case
