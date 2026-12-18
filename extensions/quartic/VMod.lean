import VOps

namespace FastLaw.TM
open WG.Tape WG.Gen
open Hom (Mat)
open Residue (reduce)

section
variable {d w q : ℕ}

private theorem cast_val (z : ℤ) (hq : 2 ≤ q) :
    (z : ZMod q).val =
      if z < 0 then
        if z.natAbs % q = 0 then z.natAbs % q else q - z.natAbs % q
      else z.natAbs % q := by
  let _ : NeZero q := ⟨by omega⟩
  by_cases neg : z < 0
  · rw [ite_eq_left neg]
    have eq : (z : ZMod q) = -(z.natAbs : ZMod q) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]
      exact congrArg (fun n : ℤ => (n : ZMod q)) (by omega)
    rw [eq, ← ZMod.val_natCast]
    by_cases h : (z.natAbs : ZMod q) = 0
    · simp [h]
    let _ : NeZero (z.natAbs : ZMod q) := ⟨h⟩
    rw [ite_eq_right (mt (ZMod.val_eq_zero _).mp h), ZMod.val_neg_of_ne_zero]
  · have eq : (z : ZMod q) = (z.natAbs : ZMod q) := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg (by omega : 0 ≤ z)]
    rw [ite_eq_right neg, eq, ZMod.val_natCast]

private def lifted (X : Mat (ZMod q) d) : Mat ℤ d :=
  fun i j => ((X i j).val : ℤ)

private theorem safe_lift (X : Mat (ZMod q) d) (hq : 2 ≤ q)
    (hw : q.size + q.size + d.size + 4 ≤ w) : EntrySafe w (lifted X) := by
  let _ : NeZero q := ⟨by omega⟩
  intro i j
  simp only [lifted, Int.natAbs_natCast]
  exact (ZMod.val_lt _).trans (Nat.size_le.mp (by omega))

private theorem mul_lift (X Y : Mat (ZMod q) d) (hq : 2 ≤ q)
    (hw : q.size + q.size + d.size + 4 ≤ w) : MulSafe w (lifted X) (lifted Y) := by
  let _ : NeZero q := ⟨by omega⟩
  refine ⟨safe_lift X hq hw, safe_lift Y hq hw, ?_⟩
  intro i j t
  apply lt_of_le_of_lt (Int.natAbs_sum_le _ _)
  have cell (k : Fin d) (_ : k ∈ t) : (lifted X i k * lifted Y k j).natAbs ≤ q*q := by
    simp only [lifted, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul (ZMod.val_lt _).le (ZMod.val_lt _).le
  have count : t.card ≤ d := by simpa only [Fintype.card_fin] using Finset.card_le_univ t
  calc
    _ ≤ t.card • (q*q) := Finset.sum_le_card_nsmul _ _ _ cell
    _ = t.card * (q*q) := by rw [smul_eq_mul]
    _ ≤ 2^d.size * (2^q.size * 2^q.size) :=
      Nat.mul_le_mul (count.trans (Nat.lt_size_self _).le)
        (Nat.mul_le_mul (Nat.lt_size_self _).le (Nat.lt_size_self _).le)
    _ < 2^w := by rw [← pow_add,← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega)

private theorem reduce_lift (X : Mat (ZMod q) d) (hq : 2 ≤ q) : reduce q (lifted X) = X := by
  let _ : NeZero q := ⟨by omega⟩
  ext i j
  rw [Residue.reduce_apply]
  exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

end

variable {ι : Type} {b d w q : ι → ℕ} {x : ι → Bits}
  {X Y : (i : ι) → Mat (ZMod (q i)) (d i)}

/-- Take a signed fixed-width entry to its nonnegative representative. -/
theorem V.zmval {z : ι → ℤ}
    (a : V b x (fun i => zcode (w i) (z i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size ≤ w i)
    (safe : ∀ i, (z i).natAbs < 2^w i) :
    V b x (fun i => zcode (w i) (((z i : ZMod (q i)).val) : ℤ)) := by
  have fq (i : ι) : q i < 2^w i := Nat.size_le.mp (hw i)
  have m : V b x (fun i => fixed (w i) ((z i).natAbs % q i)) := by
    refine (a.zabs.binaryMod cq (by intro; simp)).congr fun i => ?_
    rw [fixed_length, fixed_exact (safe i), fixed_exact (fq i)]
  have diff := cq.binarySub m (by intro; simp)
  have mag := a.zsign.branch (m.binaryIsZero.branch m diff) m
  refine ((V.const cw.src [false]).append mag).congr fun i => ?_
  have small : (z i).natAbs % q i < 2^w i :=
    (Nat.mod_lt _ (lt_of_lt_of_le (by decide) (hq i))).trans (fq i)
  simp only [fixed_length,fixed_exact (fq i),fixed_exact small,zcode,cast_val _ (hq i),
    Int.natAbs_natCast,decide_eq_true_eq,Int.natCast_nonneg,not_lt_of_ge,decide_false]
  split_ifs <;> rfl

theorem V.zmreduce {A : (i : ι) → Mat ℤ (d i)}
    (a : V b x (fun i => mcode (w i) (A i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i)
    (safe : ∀ i, EntrySafe (w i) (A i)) :
    V b x (fun i => zmcode (w i) (reduce (q i) (A i))) := by
  unfold zmcode mcode at *
  apply V.gridBuild a.gridLength (GridRoom.fromGrid a.dst)
  intro κ j r s u env row col
  exact ((a.weaken j env).gridGet (p:=r) (q:=s) row col).zmval (cw.weaken j env)
    (cq.weaken j env) (fun i => hq (j i)) (fun i => by have := hw (j i); omega)
    (fun i => safe (j i) _ _)

theorem V.zmmul (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmcode (w i) (X i * Y i)) := by
  have safe (i : ι) := mul_lift (X i) (Y i) (hq i) (hw i)
  have mul := V.mmul (X:=fun i => lifted (X i)) (Y:=fun i => lifted (Y i)) a c cw safe
  have exactEntry (i : ι) : EntrySafe (w i) (lifted (X i) * lifted (Y i)) := by
    intro r s
    rw [Matrix.mul_apply]
    exact (safe i).accum r s Finset.univ
  refine (mul.zmreduce cw cq hq hw exactEntry).congr fun i => ?_
  rw [map_mul, reduce_lift _ (hq i), reduce_lift _ (hq i)]

theorem V.zmeq (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => [decide (X i = Y i)]) := by
  refine (V.matrix_eq (X:=fun i => lifted (X i)) (Y:=fun i => lifted (Y i)) a c
    (fun i => safe_lift _ (hq i) (hw i)) (fun i => safe_lift _ (hq i) (hw i))).congr fun i => ?_
  apply congrArg (fun t : Bool => [t])
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨fun eq => ?_, congrArg lifted⟩
  rw [← reduce_lift (X i) (hq i),eq,reduce_lift _ (hq i)]

theorem V.zmone (cd : V b x (fun i => un (d i))) (cw : V b x (fun i => un (w i)))
    (hq : ∀ i, 2 ≤ q i) (room : GridRoom b d w) (_hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmcode (w i) (1 : Mat (ZMod (q i)) (d i))) := by
  refine (cd.mone cw room).congr fun i => ?_
  have eq : lifted (1 : Mat (ZMod (q i)) (d i)) = 1 := by
    ext r s
    by_cases h : r = s <;>
      simp [lifted, Matrix.one_apply, h, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (hq i)]
  exact congrArg (mcode (w i)) eq.symm

#print axioms V.zmval
#print axioms V.zmreduce
#print axioms V.zmmul
#print axioms V.zmeq
#print axioms V.zmone
end FastLaw.TM
