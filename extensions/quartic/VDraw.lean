import VMod

namespace FastLaw.TM
open WG.Tape WG.Gen

variable {ι : Type} {b k : ι → ℕ} {x v : ι → Bits}

/-- Drop a unary number of bits, saturating at the empty list. -/
theorem V.dropBits (a : V b x v) (n : V b x (fun i => un (k i))) :
    V b x (fun i => (v i).drop (k i)) := by
  refine n.scan (s:=fun i t => (v i).drop t) (by simpa using a)
    (Lin.mono (a.dst.sub (fun j : Ix k => j.val.1)) (fun i => by
      rw [List.length_drop]; exact Nat.sub_le ..)) ?_
  intro κ j t u _ _ _ state
  refine state.tail.congr fun i => ?_
  rw [← List.drop_drop]
  cases (v (j i)).drop (t i) <;> rfl

/-- Read at most the requested number of bits. No padding is added. -/
theorem V.takeBits (a : V b x v) (n : V b x (fun i => un (k i))) :
    V b x (fun i => (v i).take (k i)) := by
  refine n.scan (s:=fun i t => (v i).take t) (by simpa using V.const a.src [])
    (Lin.mono (a.dst.sub (fun j : Ix k => j.val.1)) (fun i => by
      rw [List.length_take]; exact min_le_right ..)) ?_
  intro κ j t u _ env idx state
  have next := (a.weaken j env).dropBits idx
  refine (next.isEmpty.branch state (state.append next.head)).congr fun i => ?_
  by_cases h : t i < (v (j i)).length
  · rw [List.drop_eq_getElem_cons h,List.take_succ_eq_append_getElem h]
    rfl
  · have le := not_lt.mp h
    rw [List.drop_eq_nil_of_le le, List.take_of_length_le le,
      List.take_of_length_le (le.trans (Nat.le_succ _))]
    rfl

#print axioms V.dropBits
#print axioms V.takeBits

end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Gen
open Hom (Mat)

variable {ι : Type} {b d w q : ι → ℕ} {x v : ι → Bits}

/-- The fixed-length matrix enumeration is onto, without an injectivity requirement.
A field can be any w-bit word. Its nonnegative representative is reduced mod q. -/
theorem V.drawMatrix (a : V b x v)
    (cd : V b x (fun i => un (d i))) (cw : V b x (fun i => un (w i)))
    (cq : V b x (fun i => fixed (w i) (q i)))
    (_hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size+(q i).size+(d i).size+4 ≤ w i)
    (room : GridRoom b d w)
    (len : ∀ i, (v i).length = d i*d i*w i) :
    V b x (fun i => zmcode (w i) (draw (d i) (q i) (w i) (v i))) := by
  unfold zmcode mcode
  apply V.gridBuild cd room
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
  have block : V (fun i => b (j i)) u z := by
    have width := cw.weaken j env
    have offset (i : κ) : (r i).val*d (j i)+(s i).val ≤ d (j i)*d (j i) := by
      have e := Nat.mul_le_mul_right (d (j i)) (r i).isLt
      rw [Nat.succ_mul] at e
      have := (s i).isLt
      omega
    exact ((a.weaken j env).dropBits
      (((row.mul (cd.weaken j env) ((room.sq.sub j).mono
        fun i => (Nat.le_add_right _ _).trans (offset i))).add col).mul width
        ((room.packet.sub j).mono fun i => Nat.mul_le_mul_right _ (offset i)))).takeBits width
  have res := block.binaryMod (cq.weaken j env)
    (fun i => (size i).trans (fixed_length _ _).symm)
  refine ((V.const env.src [false]).append res).congr fun i => ?_
  have small : q (j i) < 2^w (j i) := Nat.size_le.mp (by have := hw (j i); omega)
  rw [size, fixed_exact small]
  simp only [draw,z,pos,zcode,Int.natCast_nonneg,not_lt_of_ge,decide_false,
    Int.natAbs_natCast,ZMod.val_natCast]
  rfl

#print axioms V.drawMatrix
end FastLaw.TM
