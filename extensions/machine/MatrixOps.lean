import Signed
import MatrixCode
import WordCost

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Height
open Hom (Mat Slot)

section Bounds
variable {d a m w s width : ℕ}

def EntrySafe (w : ℕ) (X : Mat ℤ d) : Prop := ∀ i j, (X i j).natAbs < 2^w

structure MulSafe (w : ℕ) (X Y : Mat ℤ d) : Prop where
  left : EntrySafe w X
  right : EntrySafe w Y
  accum : ∀ i j (t : Finset (Fin d)), (∑ k ∈ t, X i k * Y k j).natAbs < 2^w

theorem eval_mul_safe {A : Fin a → Mat ℚ d} {u v : List (Fin a)} {X Y : Mat ℤ d}
    (safe : evalSafe A u v width) (big : width ≤ w)
    (hx : evalRange A u v X) (hy : evalRange A u v Y) : MulSafe w X Y := by
  have le (z : ℤ) (h : z.natAbs.size + 1 ≤ width) : z.natAbs < 2^w :=
    Nat.size_le.mp (by omega)
  exact ⟨fun i j => le _ (safe.1 X hx i j), fun i j => le _ (safe.1 Y hy i j),
    fun i j t => le _ (safe.2 X Y hx hy i j t)⟩

structure GramSafe (w m : ℕ) (X Y : Mat ℤ d) : Prop where
  left : EntrySafe w X
  right : EntrySafe w Y
  accum : ∀ t : Finset (Slot d), (∑ k ∈ t, X k.1 k.2 * Y k.1 k.2).natAbs < 2^w
  powers : ∀ j ≤ m, (gramEntry X Y j).natAbs < 2^w

theorem gram_safe (A : Fin a → Mat ℚ d) (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hm : m ≤ L d) (X Y : Mat ℚ d)
    (hx : X ∈ Hom.short A (N d+1)) (hy : Y ∈ Hom.short A (N d+1))
    (big : Hom.width d s ≤ w) : GramSafe w m (numerator X) (numerator Y) := by
  have strict : 2^(2^(33*d^3)*(s+1)) < (2:ℕ)^w := by
    apply Nat.pow_lt_pow_right (by decide)
    have pos := pow_pos hd 3
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide) (by omega : 33*d^3 < 40*d^3)) (Nat.succ_pos s)) big
  have entry (Z : Mat ℚ d) (hz : Z ∈ Hom.short A (N d+1)) : EntrySafe w (numerator Z) := by
    intro i j
    have le := (gram_input_bounds A hd hb hm Z Z hz hz).1 (i,j)
    rw [Int.natAbs_mul] at le
    exact lt_of_le_of_lt (by nlinarith : (numerator Z i j).natAbs ≤
      (numerator Z i j).natAbs * (numerator Z i j).natAbs) (le.trans_lt strict)
  obtain ⟨_, parts, pow⟩ := gram_input_bounds A hd hb hm X Y hx hy
  exact ⟨entry X hx, entry Y hy, fun t => (parts t).trans_lt strict,
    fun j hj => (pow j hj).trans_lt strict⟩
end Bounds

variable {ι : Type} {b d w m : ι → ℕ} {x : ι → Bits}
  {X Y : (i : ι) → Mat ℤ (d i)}

theorem Fits.signed (hw : Small b w) (z : ι → ℤ) : Fits b (fun i => zcode (w i) (z i)) :=
  (hw.add (Small.num b 1)).mono fun _ => (zcode_length _ _).le

private def firstSlots {n : ℕ} (j : ℕ) := (Finset.univ : Finset (Fin n)).filter (fun k => k.val < j)

private theorem first_succ {n : ℕ} (p : Fin n) :
    firstSlots (p.val+1) = insert p (firstSlots p.val) := by
  ext k
  simp only [firstSlots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff]
  omega

/-- Bounded accumulation. The singleton bounds also justify the encoding
of each summand before the addition. -/
theorem F.zsum {f : (i : ι) → Fin (d i) → ℤ}
    (size : F b x (fun i => un (d i))) (cw : F b x (fun i => un (w i)))
    (bound : ∀ i (t : Finset (Fin (d i))), (∑ k ∈ t, f i k).natAbs < 2^(w i))
    (cell : ∀ {κ : Type} (j : κ → ι) (p : (a : κ) → Fin (d (j a))) {u : κ → Bits},
      F (fun a => b (j a)) u (fun a => x (j a)) →
      F (fun a => b (j a)) u (fun a => un (p a).val) →
      F (fun a => b (j a)) u (fun a => zcode (w (j a)) (f (j a) (p a)))) :
    F b x (fun i => zcode (w i) (∑ k, f i k)) := by
  let acc := fun i r => ∑ k ∈ firstSlots r, f i k
  let code := fun i r => zcode (w i) (acc i r)
  have start : F b x (fun i => code i 0) :=
    (cw.zconst 0).congr fun i => by simp [code, acc, firstSlots]
  have whole : F b x (fun i => code i (d i)) := by
    refine size.scan (s := code) start
      (Fits.signed (cw.dst.number.sub (fun j : Ix d => j.val.1)) _) ?_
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

theorem F.zpow {z : ι → ℤ} (a : F b x (fun i => zcode (w i) (z i)))
    (cw : F b x (fun i => un (w i))) (cm : F b x (fun i => un (m i)))
    (base : ∀ i, (z i).natAbs < 2^w i)
    (safe : ∀ i j, j ≤ m i → (z i ^ j).natAbs < 2^w i) :
    F b x (fun i => zcode (w i) (z i ^ m i)) := by
  refine cm.scan (s := fun i k => zcode (w i) (z i ^ k))
    (by simpa using cw.zconst 1)
    (Fits.signed (cw.dst.number.sub (fun j : Ix m => j.val.1)) _) ?_
  intro κ j k u lt input _ state
  exact (state.zmul (a.weaken j input) (fun i => safe _ _ (lt i).le)
    (fun i => base _)).congr fun i => by rw [pow_succ]

theorem F.mmul (a : F b x (fun i => mcode (w i) (X i)))
    (c : F b x (fun i => mcode (w i) (Y i))) (cw : F b x (fun i => un (w i)))
    (safe : ∀ i, MulSafe (w i) (X i) (Y i)) :
    F b x (fun i => mcode (w i) (X i * Y i)) := by
  unfold mcode at *
  have dim := a.gridLength
  apply F.gridBuild dim
  intro κ j p q u input row col
  simp only [Matrix.mul_apply]
  apply F.zsum (f := fun i k => X (j i) (p i) k * Y (j i) k (q i))
    (dim.weaken j input) (cw.weaken j input) (fun i => (safe (j i)).accum (p i) (q i))
  intro σ l k v env idx
  have left := ((a.weaken j input).weaken l env).gridGet (p:=fun i => p (l i)) (q:=k)
    (row.weaken l env) idx
  have right := ((c.weaken j input).weaken l env).gridGet (p:=k) (q:=fun i => q (l i))
    idx (col.weaken l env)
  exact left.zmul right (fun i => (safe _).left _ _) (fun i => (safe _).right _ _)

def dot {n : ℕ} (X Y : Mat ℤ n) : ℤ :=
  ∑ k : Slot n, X k.1 k.2 * Y k.1 k.2

theorem F.dotProduct (a : F b x (fun i => mcode (w i) (X i)))
    (c : F b x (fun i => mcode (w i) (Y i))) (cw : F b x (fun i => un (w i)))
    (safe : ∀ i, GramSafe (w i) (m i) (X i) (Y i)) :
    F b x (fun i => zcode (w i) (dot (X i) (Y i))) := by
  unfold mcode at a c
  have dim := a.gridLength
  have rows (i : ι) (t : Finset (Fin (d i))) :
      (∑ r ∈ t, ∑ k, X i r k * Y i r k).natAbs < 2^w i := by
    have e := (safe i).accum (t ×ˢ Finset.univ)
    rw [Finset.sum_product] at e
    exact e
  have cols (i : ι) (r : Fin (d i)) (t : Finset (Fin (d i))) :
      (∑ k ∈ t, X i r k * Y i r k).natAbs < 2^w i := by
    have e := (safe i).accum ({r} ×ˢ t)
    rw [Finset.sum_product, Finset.sum_singleton] at e
    exact e
  unfold dot
  simp only [Slot, Fintype.sum_prod_type]
  apply F.zsum (f := fun i r => ∑ k, X i r k * Y i r k) dim cw rows
  intro κ j p u input row
  apply F.zsum (f := fun i k => X (j i) (p i) k * Y (j i) (p i) k)
    (dim.weaken j input) (cw.weaken j input) (fun i => cols (j i) (p i))
  intro σ l k v env idx
  have left := ((a.weaken j input).weaken l env).gridGet (p:=fun i => p (l i)) (q:=k)
    (row.weaken l env) idx
  have right := ((c.weaken j input).weaken l env).gridGet (p:=fun i => p (l i)) (q:=k)
    (row.weaken l env) idx
  exact left.zmul right (fun i => (safe _).left _ _) (fun i => (safe _).right _ _)

theorem F.gramPower (a : F b x (fun i => mcode (w i) (X i)))
    (c : F b x (fun i => mcode (w i) (Y i))) (cw : F b x (fun i => un (w i)))
    (cm : F b x (fun i => un (m i))) (safe : ∀ i, GramSafe (w i) (m i) (X i) (Y i)) :
    F b x (fun i => zcode (w i) (gramEntry (X i) (Y i) (m i))) :=
  (a.dotProduct c cw safe).zpow cw cm
    (fun i => (safe i).accum Finset.univ) (fun i => (safe i).powers)

#print axioms eval_mul_safe
#print axioms gram_safe
#print axioms Fits.signed
#print axioms F.zsum
#print axioms F.zpow
#print axioms F.mmul
#print axioms F.dotProduct
#print axioms F.gramPower
end FastLaw.TM
