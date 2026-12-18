import VGcd

namespace FastLaw.TM
open WG.Tape WG.Gen
open WG.Bin (val)

section Signs
variable {ι : Type} {b w : ι → ℕ} {x : ι → Bits} {z : ι → ℤ}

theorem V.zsign (a : V b x (fun i => zcode (w i) (z i))) :
    V b x (fun i => [decide (z i < 0)]) := a.head

theorem V.zabs (a : V b x (fun i => zcode (w i) (z i))) :
    V b x (fun i => fixed (w i) (z i).natAbs) := a.tail


#print axioms V.zsign
#print axioms V.zabs

end Signs

section Integer
variable {ι : Type} {b w : ι → ℕ} {x : ι → Bits} {z y : ι → ℤ}

private theorem bitPair {p q : ι → Bool}
    (a : V b x (fun i => [p i])) (c : V b x (fun i => [q i])) (f : Bool → Bool → Bool) :
    V b x (fun i => [f (p i) (q i)]) := by
  let line := fun s => c.branch (V.const a.src [f s true]) (V.const a.src [f s false])
  refine (a.branch (line true) (line false)).congr fun i => ?_
  cases p i <;> cases q i <;> rfl

private theorem prefixSign {p : ι → Bool} {u : ι → Bits}
    (a : V b x (fun i => [p i])) (c : V b x u) :
    V b x (fun i => p i :: u i) := a.append c

theorem V.zconst (hw : V b x (fun i => un (w i))) (k : ℤ) :
    V b x (fun i => zcode (w i) k) := by
  have zero : V b x (fun i => fixed (w i) 0) :=
    hw.binaryZero.congr fun i => by simp [un]
  have one : V b x (fun i => fixed (w i) 1) := by
    refine (zero.bitScan zero (fun _ => rfl) Add.adder false true).congr fun i => ?_
    have e := Add.value_mod true (fixed (w i) 0) (fixed (w i) 0) rfl
    simp only [fixed_val, Nat.zero_mod, zero_add, fixed_length,
      show WG.Bin.bit true = 1 from rfl] at e
    have len := Add.length false true (fixed (w i) 0) (fixed (w i) 0)
    rw [fixed_length] at len
    exact (fixed_unique _ len e).trans (fixed_mod _ _)
  have mag : V b x (fun i => fixed (w i) k.natAbs) := by
    refine (one.binaryProd (V.const hw.src (WG.Bin.digits k.natAbs))).congr fun i => ?_
    rw [fixed_length, fixed_val, WG.Bin.digits_val,
      ← fixed_mod (w i) (_ * _), Nat.mod_mul_mod, one_mul, fixed_mod]
  exact prefixSign (V.const hw.src [decide (k < 0)]) mag

variable (a : V b x (fun i => zcode (w i) (z i)))
  (c : V b x (fun i => zcode (w i) (y i)))
  (hz : ∀ i, (z i).natAbs < 2^(w i)) (hy : ∀ i, (y i).natAbs < 2^(w i))

private theorem sameWidth (i : ι) :
    (fixed (w i) (z i).natAbs).length = (fixed (w i) (y i).natAbs).length := by simp

include a c hz hy in
theorem V.zeq : V b x (fun i => [decide (z i = y i)]) := by
  have signs := bitPair a.zsign c.zsign (· == ·)
  have mag := a.zabs.binaryEq c.zabs sameWidth
  refine (signs.branch mag (V.const a.src [false])).congr fun i => ?_
  rw [fixed_exact (hz i), fixed_exact (hy i)]
  by_cases s : z i < 0 <;> by_cases t : y i < 0 <;>
    simp [s,t] <;> omega

include a hz in
theorem V.zneg : V b x (fun i => zcode (w i) (-z i)) := by
  have neg := a.zsign.branch (V.const a.src [false]) (V.const a.src [true])
  have sig := a.zabs.binaryIsZero.branch (V.const a.src [false]) neg
  refine (sig.append a.zabs).congr fun i => ?_
  rw [fixed_exact (hz i)]
  rcases lt_trichotomy (z i) 0 with h|h|h
  · simp [zcode, h, h.ne, h.not_gt]
  · simp [zcode, h, fixed_zero]
  · simp [zcode, h, h.ne', h.not_gt]

private theorem code_of_abs (w : ℕ) (z : ℤ) (s : Bool) (n : ℕ)
    (sign : s = true ↔ z < 0) (abs : n = z.natAbs) :
    s :: fixed w n = zcode w z := by
  rw [abs, show s = decide (z < 0) from Bool.eq_iff_iff.mpr (by simpa using sign)]
  rfl

include a c hz hy in
theorem V.zadd : V b x (fun i => zcode (w i) (z i + y i)) := by
  have signs := bitPair a.zsign c.zsign (· == ·)
  have total := a.zabs.binaryAdd c.zabs sameWidth
  have lt := a.zabs.binaryLess c.zabs sameWidth
  have gt := c.zabs.binaryLess a.zabs sameWidth
  have left := a.zabs.binarySub c.zabs sameWidth
  have right := c.zabs.binarySub a.zabs sameWidth
  have diff := lt.branch (prefixSign c.zsign right)
    (gt.branch (prefixSign a.zsign left) (prefixSign (V.const a.src [false]) a.zabs.binaryZero))
  refine (signs.branch (prefixSign a.zsign total) diff).congr fun i => ?_
  simp only [fixed_length, fixed_exact (hz i), fixed_exact (hy i), beq_iff_eq,
    decide_eq_true_eq]
  by_cases s : z i < 0 <;> by_cases t : y i < 0 <;>
    simp only [s,t,decide_true,decide_false,Bool.true_eq_false,Bool.false_eq_true,↓reduceIte] <;>
    (try split_ifs) <;> apply code_of_abs <;> (try simp) <;> omega

include a c hz hy in
theorem V.zsub : V b x (fun i => zcode (w i) (z i - y i)) := by
  have neg := c.zneg hy
  simpa only [sub_eq_add_neg] using a.zadd neg hz (fun i => by simpa using hy i)

private def productSign (z y : ℤ) : Bool :=
  if decide (z.natAbs = 0) then false else
  if decide (y.natAbs = 0) then false else
  xor (decide (z < 0)) (decide (y < 0))

private theorem product_sign (z y : ℤ) : productSign z y = decide (z*y < 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [productSign, decide_eq_true_eq, mul_neg_iff]
  split_ifs <;> simp <;> omega

include a c hz hy in
private theorem signMul : V b x (fun i => [decide (z i*y i < 0)]) := by
  have diff := bitPair a.zsign c.zsign xor
  have z0 := a.zabs.binaryIsZero
  have y0 := c.zabs.binaryIsZero
  have no := V.const a.src [false]
  refine (z0.branch no (y0.branch no diff)).congr fun i => ?_
  rw [fixed_exact (hz i), fixed_exact (hy i), ← product_sign, productSign]
  split_ifs <;> rfl

include a c hz hy in
theorem V.zmul : V b x (fun i => zcode (w i) (z i * y i)) := by
  refine (prefixSign (signMul a c hz hy) (a.zabs.binaryProd c.zabs)).congr fun i => ?_
  rw [fixed_length, fixed_exact (hz i), fixed_exact (hy i), zcode, Int.natAbs_mul]

include a c hz hy in
theorem V.zdiv (hdiv : ∀ i, y i ∣ z i) (hne : ∀ i, y i ≠ 0) :
    V b x (fun i => zcode (w i) (z i / y i)) := by
  refine (prefixSign (signMul a c hz hy) (a.zabs.binaryDiv c.zabs sameWidth)).congr fun i => ?_
  rw [fixed_length, fixed_exact (hz i), fixed_exact (hy i)]
  apply code_of_abs
  · have eq : z i * y i = z i / y i * (y i)^2 := by
      rw [sq, ← mul_assoc, Int.ediv_mul_cancel (hdiv i)]
    rw [decide_eq_true_eq, eq]
    have pos := sq_pos_of_ne_zero (hne i)
    simp [mul_neg_iff, pos, pos.not_gt]
  · have eq := congrArg Int.natAbs (Int.ediv_mul_cancel (hdiv i))
    rw [Int.natAbs_mul] at eq
    rw [← eq]
    exact Nat.mul_div_cancel _ (Int.natAbs_pos.mpr (hne i))

#print axioms V.zconst
#print axioms V.zeq
#print axioms V.zneg
#print axioms V.zadd
#print axioms V.zsub
#print axioms V.zmul
#print axioms V.zdiv
end Integer

section RationalInput
variable {ι : Type} {b w : ι → ℕ} {x y : ι → Bits}

/-- Re-encode an arbitrary little-endian field at the requested width.
Multiplication by the word representing one also implements truncation. -/
theorem V.toFixed (a : V b x y) (cw : V b x (fun i => un (w i))) :
    V b x (fun i => fixed (w i) (val (y i))) := by
  refine ((cw.zconst 1).zabs.binaryProd a).congr fun i => ?_
  rw [fixed_length, fixed_val, Int.natAbs_one,
    ← fixed_mod (w i) (_ * _), Nat.mod_mul_mod, one_mul, fixed_mod]

theorem V.natCode {m : ι → ℕ} (a : V b x (fun i => fixed (w i) (m i))) :
    V b x (fun i => zcode (w i) (m i : ℤ)) := by
  refine ((V.const a.src [false]).append a).congr fun i => ?_
  simp [zcode]

private theorem canonical_abs (r : ℚ) :
    (WG.Raw.put r).p ++ (WG.Raw.put r).n = WG.Bin.digits r.num.natAbs := by
  unfold WG.Raw.put
  split <;> simp

private theorem canonical_sign (r : ℚ) :
    (!(WG.Raw.put r).n.isEmpty) = decide (r.num < 0) := by
  unfold WG.Raw.put
  split
  · rename_i h
    simp [not_lt_of_ge h]
  · rename_i h
    have neg := lt_of_not_ge h
    have ne : WG.Bin.digits r.num.natAbs ≠ [] := by
      intro e
      have z := WG.Bin.digits_val r.num.natAbs
      rw [e,val] at z
      omega
    simp [ne,neg]

theorem V.readRational {r : ι → ℚ}
    (cw : V b x (fun i => un (w i)))
    (p : V b x (fun i => (WG.Raw.put (r i)).p))
    (n : V b x (fun i => (WG.Raw.put (r i)).n))
    (q : V b x (fun i => (WG.Raw.put (r i)).d)) :
    V b x (fun i => zcode (w i) (r i).num) ∧
    V b x (fun i => fixed (w i) (r i).den) := by
  have abs := ((p.append n).congr (z:=fun i => WG.Bin.digits (r i).num.natAbs)
    (fun i => canonical_abs _)).toFixed cw
  constructor
  · refine (n.nonempty.append abs).congr fun i => ?_
    rw [canonical_sign,WG.Bin.digits_val]
    rfl
  · refine (q.toFixed cw).congr fun i => ?_
    have eq : (WG.Raw.put (r i)).d = WG.Bin.digits (r i).den := by
      unfold WG.Raw.put
      split <;> rfl
    rw [eq,WG.Bin.digits_val]


#print axioms V.toFixed
#print axioms V.natCode
#print axioms V.readRational
end RationalInput
end FastLaw.TM
