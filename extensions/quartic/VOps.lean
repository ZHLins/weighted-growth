import VGrid
import VSigned

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Height
open Hom (Mat Slot)

variable {ι : Type} {b d w m : ι → ℕ} {x : ι → Bits}
  {X Y : (i : ι) → Mat ℤ (d i)}

theorem Sized.signed (hw : Lin b w) (z : ι → ℤ) : Sized b (fun i => zcode (w i) (z i)) :=
  (hw.add (Lin.num b 1)).mono fun _ => (zcode_length _ _).le

private def firstSlots {n : ℕ} (j : ℕ) := (Finset.univ : Finset (Fin n)).filter (fun k => k.val < j)

private theorem first_succ {n : ℕ} (p : Fin n) :
    firstSlots (p.val+1) = insert p (firstSlots p.val) := by
  ext k
  simp only [firstSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

/-- Bounded accumulation. The singleton bounds also justify the encoding
of each summand before the addition. -/
theorem V.zsum {f : (i : ι) → Fin (d i) → ℤ}
    (size : V b x (fun i => un (d i))) (cw : V b x (fun i => un (w i)))
    (bound : ∀ i (t : Finset (Fin (d i))), (∑ k ∈ t, f i k).natAbs < 2^(w i))
    (cell : ∀ {κ : Type} (j : κ → ι) (p : (a : κ) → Fin (d (j a))) {u : κ → Bits},
      V (fun a => b (j a)) u (fun a => x (j a)) →
      V (fun a => b (j a)) u (fun a => un (p a).val) →
      V (fun a => b (j a)) u (fun a => zcode (w (j a)) (f (j a) (p a)))) :
    V b x (fun i => zcode (w i) (∑ k, f i k)) := by
  let acc := fun i r => ∑ k ∈ firstSlots r, f i k
  let code := fun i r => zcode (w i) (acc i r)
  have start : V b x (fun i => code i 0) :=
    (cw.zconst 0).congr fun i => by simp [code, acc, firstSlots]
  have whole : V b x (fun i => code i (d i)) := by
    refine size.scan (s := code) start
      (Sized.signed (cw.dst.number.sub (fun j : Ix d => j.val.1)) _) ?_
    intro κ j k u lt input idx state
    let p := fun i => (⟨k i, lt i⟩ : Fin (d (j i)))
    have addend := cell j p input idx
    have inside : ∀ i, (f (j i) (p i)).natAbs < 2^w (j i) := fun i => by
      simpa only [Finset.sum_singleton] using bound (j i) {p i}
    unfold code at state
    refine (state.zadd addend (fun i => bound (j i) _) inside).congr fun i => ?_
    have eq : firstSlots (k i + 1) = insert (p i) (firstSlots (k i)) := first_succ (p i)
    have non : p i ∉ firstSlots (k i) := by simp [firstSlots, p]
    unfold code acc
    rw [eq, Finset.sum_insert non, add_comm]
  refine whole.congr fun i => ?_
  have eq : firstSlots (n:=d i) (d i) = Finset.univ := by
    ext k
    simp [firstSlots]
  unfold code acc
  rw [eq]

theorem V.mmul (a : V b x (fun i => mcode (w i) (X i)))
    (c : V b x (fun i => mcode (w i) (Y i))) (cw : V b x (fun i => un (w i)))
    (safe : ∀ i, MulSafe (w i) (X i) (Y i)) :
    V b x (fun i => mcode (w i) (X i * Y i)) := by
  unfold mcode at *
  have dim := a.gridLength
  apply V.gridBuild dim (GridRoom.fromGrid a.dst)
  intro κ j p q u input row col
  simp only [Matrix.mul_apply]
  apply V.zsum (f := fun i k => X (j i) (p i) k * Y (j i) k (q i))
    (dim.weaken j input) (cw.weaken j input) (fun i => (safe (j i)).accum (p i) (q i))
  intro σ l k v env idx
  have left := ((a.weaken j input).weaken l env).gridGet (p:=fun i => p (l i)) (q:=k)
    (row.weaken l env) idx
  have right := ((c.weaken j input).weaken l env).gridGet (p:=k) (q:=fun i => q (l i))
    idx (col.weaken l env)
  exact left.zmul right (fun i => (safe _).left _ _) (fun i => (safe _).right _ _)


end FastLaw.TM

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input
open Hom (Mat)

private theorem value_eq {u v : Bits} (h : u.length = v.length) :
    WG.Bin.val u = WG.Bin.val v ↔ u = v := by
  refine ⟨fun e => ?_, congrArg WG.Bin.val⟩
  have eq := congrArg (fixed u.length) e
  rw [fixed_self, h, fixed_self] at eq
  exact eq

section Eval
variable {ι : Type} {b d w : ι → ℕ} {x v : ι → Bits}
  {X Y : (i : ι) → Mat ℤ (d i)}

theorem V.matrix_eq (a : V b x (fun i => mcode (w i) (X i)))
    (c : V b x (fun i => mcode (w i) (Y i)))
    (hx : ∀ i, EntrySafe (w i) (X i)) (hy : ∀ i, EntrySafe (w i) (Y i)) :
    V b x (fun i => [decide (X i = Y i)]) := by
  have len (i : ι) : (mcode (w i) (X i)).length = (mcode (w i) (Y i)).length := by
    simp only [mcode, grid_length]
  refine (a.binaryEq c len).congr fun i => ?_
  apply congrArg (fun t : Bool => [t])
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq,
    value_eq (len i), mcode_inj (hx i) (hy i)])

theorem V.mone (size : V b x (fun i => un (d i))) (cw : V b x (fun i => un (w i)))
    (room : GridRoom b d w) :
    V b x (fun i => mcode (w i) (1 : Mat ℤ (d i))) := by
  unfold mcode
  apply V.gridBuild size room
  intro κ j p q u input row col
  have scale := cw.weaken j input
  refine ((row.natEq col).branch (scale.zconst 1) (scale.zconst 0)).congr fun i => ?_
  by_cases h : (p i).val = (q i).val <;> simp [Matrix.one_apply, Fin.ext_iff, h]

end Eval
#print axioms V.mmul
#print axioms V.matrix_eq
#print axioms V.mone
end FastLaw.TM
