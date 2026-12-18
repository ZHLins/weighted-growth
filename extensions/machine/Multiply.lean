import Length
import Iter
import Branch

namespace FastLaw.TM
open WG.Tape WG.Gen
open WG.Bin (val bit)

namespace Product

structure State where
  acc : Bits
  shift : Bits
  rem : Bits

def encode (r : State) := duo r.acc (duo r.shift r.rem)

/-- Consume the low multiplier bit, add the selected multiple and
double the multiple. Both additions discard the outgoing carry. -/
def next (r : State) : State :=
  ⟨if r.rem.headD false then Add.sum false false r.acc r.shift else r.acc,
   Add.sum false false r.shift r.shift, r.rem.tail⟩

def run (u v : Bits) (n : ℕ) : State :=
  Nat.rec ⟨List.replicate u.length false, u, v⟩ (fun _ r => next r) n

theorem run_succ (u v : Bits) (n : ℕ) : run u v (n+1) = next (run u v n) := rfl

theorem widths (u v : Bits) (n : ℕ) :
    (run u v n).acc.length = u.length ∧ (run u v n).shift.length = u.length ∧
      (run u v n).rem.length = v.length - n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨a,s,r⟩ := ih
    rw [run_succ]
    simp only [next, Add.length, List.length_tail, s, r]
    split <;> simp [Add.length, a, Nat.sub_sub]

theorem zero_value (n : ℕ) : val (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, val, ih, bit]

theorem decomposition (w : Bits) : val w = bit (w.headD false) + 2 * val w.tail := by
  cases w <;> rfl

def total (r : State) := val r.acc + val r.shift * val r.rem

theorem conserved (r : State) (h : r.acc.length = r.shift.length) :
    total (next r) ≡ total r [MOD 2^r.acc.length] := by
  have a : val (next r).acc ≡ val r.acc + val r.shift * bit (r.rem.headD false)
      [MOD 2^r.acc.length] := by
    cases e : r.rem.headD false
    · simp only [next, e]
      simp [bit, Nat.ModEq]
    · simp only [next, e, ite_true, Add.value_mod false _ _ h]
      simpa [bit] using Nat.mod_modEq (val r.acc + val r.shift) (2^r.acc.length)
  have b : val (next r).shift ≡ val r.shift + val r.shift [MOD 2^r.acc.length] := by
    rw [h]
    simp only [next, Add.value_mod false _ _ rfl]
    simpa [bit] using Nat.mod_modEq (val r.shift + val r.shift) (2^r.shift.length)
  apply (a.add (b.mul_right (val r.rem.tail))).trans
  rw [total, decomposition r.rem]
  unfold Nat.ModEq
  congr 1
  ring

theorem invariant (u v : Bits) (n : ℕ) : total (run u v n) ≡ val u * val v [MOD 2^u.length] := by
  induction n with
  | zero => simp [total, run, zero_value, Nat.ModEq]
  | succ n ih =>
    obtain ⟨a,s,_⟩ := widths u v n
    have e := conserved (run u v n) (a.trans s.symm)
    rw [a] at e
    exact e.trans ih

/-- The width is given by the first input. The multiplier may have a
different width. In particular both widths can be zero. -/
def low (u v : Bits) := (run u v v.length).acc

theorem length (u v : Bits) : (low u v).length = u.length := (widths u v v.length).1

theorem value (u v : Bits) : val (low u v) = val u * val v % 2^u.length := by
  have e : (run u v v.length).rem = [] :=
    List.length_eq_zero_iff.mp ((widths u v v.length).2.2.trans (Nat.sub_self _))
  have h := invariant u v v.length
  have small : val (low u v) < 2^u.length := (length u v) ▸ WG.Bin.val_lt (low u v)
  have z : total (run u v v.length) = val (low u v) := by simp [total, e, val, low]
  rw [z, Nat.ModEq, Nat.mod_eq_of_lt small] at h
  exact h

def full (u v : Bits) := low (u ++ List.replicate v.length false) v

theorem full_length (u v : Bits) : (full u v).length = u.length + v.length := by
  rw [full, length, List.length_append, List.length_replicate]

theorem full_value (u v : Bits) : val (full u v) = val u * val v := by
  have pad : val (u ++ List.replicate v.length false) = val u := by
    induction u with
    | nil => exact zero_value _
    | cons a u ih => rw [List.cons_append, val, val, ih]
  rw [full, value, pad, List.length_append, List.length_replicate,
    pow_add, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt (WG.Bin.val_lt u) (WG.Bin.val_lt v))]

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem advance {r : ι → State} (h : F b x (fun i => encode (r i)))
    (same : ∀ i, (r i).acc.length = (r i).shift.length) :
    F b x (fun i => encode (next (r i))) := by
  unfold encode at h
  have acc := h.fst
  have shift := h.snd.fst
  have rem := h.snd.snd
  exact (rem.head.branch (acc.modAdd shift same) acc).pair
    ((shift.modAdd shift (fun _ => rfl)).pair rem.tail)

theorem small_state (a : Fits b u) (c : Fits b v) :
    Fits (subB b (fun i => (v i).length))
      (fun j => encode (run (u j.val.1) (v j.val.1) j.val.2)) := by
  let n := fun i => (v i).length
  have left := a.sub (fun j : Ix n => j.val.1)
  have right := c.sub (fun j : Ix n => j.val.1)
  apply Fits.duo
  · exact Small.mono left (fun _ => (widths ..).1.le)
  apply Fits.duo
  · exact Small.mono left (fun _ => (widths ..).2.1.le)
  exact Small.mono right (fun _ => (widths ..).2.2.le.trans (Nat.sub_le _ _))

end Product

variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

theorem F.mulLow (a : F b x u) (c : F b x v) :
    F b x (fun i => Product.low (u i) (v i)) := by
  let s := fun i k => Product.encode (Product.run (u i) (v i) k)
  have start : F b x (fun i => s i 0) := a.zeroBits.pair (a.pair c)
  have finish : F b x (fun i => s i (v i).length) := by
    refine c.length.scan (s := s) start (Product.small_state a.dst c.dst) ?_
    intro κ j k z _ _ _ state
    apply Product.advance (r := fun i => Product.run (u (j i)) (v (j i)) (k i)) state
    intro i
    obtain ⟨l, r, _⟩ := Product.widths (u (j i)) (v (j i)) (k i)
    exact l.trans r.symm
  unfold s Product.encode at finish
  exact finish.fst

theorem F.binaryMul (a : F b x u) (c : F b x v) (_len : ∀ i, (u i).length = (v i).length) :
    ∃ z, F b x z ∧ ∀ i, (z i).length = (u i).length ∧
      val (z i) = (val (u i) * val (v i)) % 2^(u i).length :=
  ⟨_, a.mulLow c, fun _ => ⟨Product.length _ _, Product.value _ _⟩⟩

/-- Zero extension before the scan preserves the entire product. -/
theorem F.mulFull (a : F b x u) (c : F b x v) :
    F b x (fun i => Product.full (u i) (v i)) :=
  (a.append c.zeroBits).mulLow c

#print axioms Product.widths
#print axioms Product.conserved
#print axioms Product.invariant
#print axioms Product.length
#print axioms Product.value
#print axioms Product.full_length
#print axioms Product.full_value
#print axioms Product.advance
#print axioms Product.small_state
#print axioms F.mulLow
#print axioms F.binaryMul
#print axioms F.mulFull
end FastLaw.TM
