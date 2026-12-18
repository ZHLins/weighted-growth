import SmallMod
import SizeFloor
import HalfReach

/-!
Finite representations and space bounds for the abstract reachability stack.
Each coordinate has a concrete fixed-width binary code. The alternate matrix
index uses an arbitrary finite enumeration, with an extra sentinel index for
scans. The estimates below count saved frames and one depth parameter. They
do not bound evaluation of Lean code, scratch space for arithmetic, or the
space used by a compiled Turing machine.
-/
namespace FastLaw.Residue
open TM (Case fixed fixed_exact fixed_length)
open WG.Tape (Bits)
open Hom (Mat)

variable {d m : ℕ}

/-- Coordinate-level binary representation, with exactly m.size bits per slot. -/
def entries (X : Mat (ZMod m) d) : Fin d → Fin d → Bits :=
  fun r c => fixed m.size (X r c).val

theorem entries_cost (X : Mat (ZMod m) d) :
    (∑ r, ∑ c, (entries X r c).length) = d^2 * m.size := by
  simp only [entries, fixed_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, pow_two, Nat.mul_assoc]

theorem entries_injective (d m : ℕ) [NeZero m] :
    Function.Injective (entries (d := d) (m := m)) := by
  intro X Y eq
  ext r c
  have val (z : ZMod m) : WG.Bin.val (fixed m.size z.val) = z.val :=
    fixed_exact (z.val_lt.trans (Nat.lt_size_self _))
  apply ZMod.val_injective m
  rw [← val (X r c), ← val (Y r c)]
  exact congrArg WG.Bin.val (congrFun (congrFun eq r) c)

theorem matrix_count (d m : ℕ) [NeZero m] :
    Fintype.card (Mat (ZMod m) d) = m^(d^2) := by
  rw [Fintype.card_congr (Matrix.of.symm :
    Mat (ZMod m) d ≃ (Fin d → Fin d → ZMod m)), Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_two]

/-- A finite enumeration is used only as a bijection, with no algorithmic
cost claimed for evaluating it or its inverse. -/
noncomputable def index (d m : ℕ) [NeZero m] :
    Mat (ZMod m) d ≃ Fin (Fintype.card (Mat (ZMod m) d)) :=
  Fintype.equivFin _

/-- The index equal to the cardinality is reserved as the end marker. -/
def scanCode (N : ℕ) (j : Fin (N+1)) : Bits := fixed N.size j.val

theorem scan_exact (N : ℕ) (j : Fin (N+1)) :
    (scanCode N j).length = N.size ∧ WG.Bin.val (scanCode N j) = j.val :=
  ⟨fixed_length .., fixed_exact ((Nat.le_of_lt_succ j.isLt).trans_lt (Nat.lt_size_self _))⟩

theorem scan_injective (N : ℕ) : Function.Injective (scanCode N) := by
  intro i j eq
  apply Fin.ext
  rw [← (scan_exact N i).2, ← (scan_exact N j).2, eq]

theorem matrix_index_size (d m : ℕ) [NeZero m] (hd : 0 < d) :
    (Fintype.card (Mat (ZMod m) d)).size ≤ d^2 * m.size := by
  rw [matrix_count, Nat.size_le, Nat.mul_comm, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self _) (pow_pos hd 2).ne'

theorem modulus_size (i : Case) (hm : m ≤ limit i) :
    m.size ≤ 24*i.d^3+i.bits.length+3 := by
  apply Nat.size_le.mpr
  apply hm.trans_lt
  unfold limit
  rw [pow_add, pow_add]
  have up := Nat.mul_le_mul_left (2^(24*i.d^3))
    (show i.bits.length + 1 ≤ 2^i.bits.length from Nat.lt_two_pow_self)
  have pos : 0 < 2^(24*i.d^3) * 2^i.bits.length := by positivity
  omega

theorem ten_square (i : Case) : 10*i.d^2 ≤ i.bits.length := by
  rw [pow_two, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mp i.square_tenth

theorem depth_size (i : Case) : 6*i.d^3+1 ≤ (i.bits.length+1)*i.d := by
  have h := Nat.mul_le_mul_right i.d (ten_square i)
  rw [Nat.mul_assoc, ← pow_succ] at h
  change 10*i.d^3 ≤ i.bits.length*i.d at h
  rw [Nat.add_mul, one_mul]
  have := i.hd
  omega

theorem modulus_size_length (i : Case) (hm : m ≤ limit i) :
    m.size ≤ 6*((i.bits.length+1)*i.d) := by
  have depth := depth_size i
  have mul := Nat.le_mul_of_pos_right (i.bits.length+1) i.hd
  have h := modulus_size i hm
  omega

theorem matrix_bits (i : Case) (hm : m ≤ limit i) :
    i.d^2 * m.size ≤ (i.bits.length+1)^2*i.d := by
  apply (Nat.mul_le_mul_left _ (modulus_size_length i hm)).trans
  rw [← Nat.mul_assoc, pow_two (i.bits.length+1), Nat.mul_assoc (i.bits.length+1)]
  apply Nat.mul_le_mul_right
  have := ten_square i
  omega

theorem matrix_bits_sqrt (i : Case) (hm : m ≤ limit i) :
    i.d^2 * m.size ≤ (i.bits.length+1)^2 * Nat.sqrt i.bits.length :=
  (matrix_bits i hm).trans (Nat.mul_le_mul_left _ (Nat.le_sqrt.mpr i.square))

theorem frame_size (i : Case) [NeZero m] (hm : m ≤ limit i) :
    frameBits i.a (Fintype.card (Mat (ZMod m) i.d)) ≤ 6*((i.bits.length+1)^2*i.d) := by
  have card := (matrix_index_size i.d m i.hd).trans (matrix_bits i hm)
  have a : i.a.size ≤ i.bits.length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (canonical_bits i.A).1
  have s : i.bits.length+1 ≤ (i.bits.length+1)^2 * i.d :=
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_right _ i.hd)
  unfold frameBits
  omega

theorem stack_size (i : Case) [NeZero m] (hm : m ≤ limit i) :
    stackBits i.a (Fintype.card (Mat (ZMod m) i.d)) (6*i.d^3) ≤
      7*(i.bits.length+1)^4 := by
  let s := i.bits.length+1
  have sq : i.d^2 ≤ s := by rw [pow_two]; exact i.square.trans (Nat.le_succ _)
  have dd : i.d ≤ s := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans sq
  have main : (6*i.d^3+1)*frameBits i.a (Fintype.card (Mat (ZMod m) i.d)) ≤ 6*s^4 := by
    calc
      _ ≤ (s*i.d)*(6*(s^2*i.d)) := Nat.mul_le_mul (depth_size i) (frame_size i hm)
      _ = 6*s^3*i.d^2 := by ring
      _ ≤ 6*s^3*s := Nat.mul_le_mul_left _ sq
      _ = _ := by ring
  have par : (6*i.d^3).size ≤ s^4 := by
    apply (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    apply ((Nat.le_succ _).trans (depth_size i)).trans
    apply (Nat.mul_le_mul_left s dd).trans
    rw [← pow_two]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  unfold stackBits
  change _ ≤ 7*s^4
  omega

#print axioms entries_cost
#print axioms entries_injective
#print axioms matrix_count
#print axioms scan_exact
#print axioms scan_injective
#print axioms matrix_index_size
#print axioms modulus_size
#print axioms ten_square
#print axioms depth_size
#print axioms modulus_size_length
#print axioms matrix_bits
#print axioms matrix_bits_sqrt
#print axioms frame_size
#print axioms stack_size
end FastLaw.Residue
