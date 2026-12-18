import ModArith
import ModSlice

namespace FastLaw.TM
open WG.Tape WG.Gen
open Hom (Mat)

/-- Use row-major order, w bits per entry, with the low bit first. -/
def draw (d q w : ℕ) (v : Bits) : Mat (ZMod q) d :=
  fun i j => ((WG.Bin.val ((v.drop ((i.val*d+j.val)*w)).take w) : ℕ) : ZMod q)

private theorem blocks_length {n w : ℕ} (f : Fin n → Bits)
    (len : ∀ i, (f i).length = w) : (List.ofFn f).flatten.length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append,len]
    rw [ih _ (fun i => len i.succ),Nat.succ_mul,Nat.add_comm]

private theorem blocks_read {n w : ℕ} (f : Fin n → Bits)
    (len : ∀ i, (f i).length = w) (i : Fin n) :
    (((List.ofFn f).flatten).drop (i.val*w)).take w = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.val_zero,Nat.zero_mul,List.drop_zero]
      exact (len 0) ▸ List.take_left
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,Nat.add_comm,← List.drop_drop]
      have e (v : Bits) : (f 0 ++ v).drop w = v := by
        rw [← len 0,List.drop_left]
      rw [e]
      exact ih _ (fun j => len j.succ) i

theorem draw_onto (d q w : ℕ) (hq : 2 ≤ q) (hw : q.size+q.size+d.size+4 ≤ w)
    (X : Mat (ZMod q) d) : ∃ v : Bits, v.length = d*d*w ∧ draw d q w v = X := by
  let _ : NeZero q := ⟨by omega⟩
  let e : Fin d × Fin d ≃ Fin (d*d) := finProdFinEquiv
  let f := fun i : Fin (d*d) => fixed w (X (e.symm i).1 (e.symm i).2).val
  have len (i) : (f i).length = w := fixed_length _ _
  refine ⟨(List.ofFn f).flatten, blocks_length f len, ?_⟩
  ext i j
  have pos : (e (i,j)).val = i.val*d+j.val := by
    change j.val + d * i.val = _
    rw [Nat.mul_comm,Nat.add_comm]
  have small : (X i j).val < 2^w := (ZMod.val_lt _).trans (Nat.size_le.mp (by omega))
  rw [draw,← pos, blocks_read f len]
  simp only [f,Equiv.symm_apply_apply,fixed_exact small,ZMod.natCast_zmod_val]

variable {ι : Type} {b d w q : ι → ℕ} {x v : ι → Bits}

/-- The fixed-length matrix enumeration is onto, without an injectivity requirement.
A field can be any w-bit word. Its nonnegative representative is reduced mod q. -/
theorem F.drawMatrix (a : F b x v)
    (cd : F b x (fun i => un (d i))) (cw : F b x (fun i => un (w i)))
    (cq : F b x (fun i => fixed (w i) (q i)))
    (_hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size+(q i).size+(d i).size+4 ≤ w i)
    (len : ∀ i, (v i).length = d i*d i*w i) :
    F b x (fun i => zmcode (w i) (draw (d i) (q i) (w i) (v i))) := by
  unfold zmcode mcode
  apply F.gridBuild cd
  intro κ j r s u env row col
  let pos := fun i => ((r i).val*d (j i)+(s i).val)*w (j i)
  let z := fun i => ((v (j i)).drop (pos i)).take (w (j i))
  have size (i) : (z i).length = w (j i) := by
    have count : (r i).val*d (j i) + (s i).val + 1 ≤ d (j i) * d (j i) := by
      have e := Nat.mul_le_mul_right (d (j i)) (r i).isLt
      rw [Nat.succ_mul] at e
      have := (s i).isLt
      omega
    have scaled := Nat.mul_le_mul_right (w (j i)) count
    rw [Nat.succ_mul] at scaled
    dsimp only [z,pos]
    rw [List.length_take,List.length_drop,len]
    exact min_eq_left (by omega)
  have block : F (fun i => b (j i)) u z := by
    have width := cw.weaken j env
    exact ((a.weaken j env).dropBits
      (((row.mul (cd.weaken j env)).add col).mul width)).takeBits width
  have res := block.binaryMod (cq.weaken j env)
    (fun i => (size i).trans (fixed_length _ _).symm)
  refine ((F.const env.src [false]).append res).congr fun i => ?_
  have small : q (j i) < 2^w (j i) := Nat.size_le.mp (by have := hw (j i); omega)
  rw [size, fixed_exact small]
  simp only [draw,z,pos,zcode,Int.natCast_nonneg,not_lt_of_ge,decide_false,
    Int.natAbs_natCast,ZMod.val_natCast]
  rfl

#print axioms draw_onto
#print axioms F.drawMatrix
end FastLaw.TM
