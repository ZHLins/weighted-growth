import MatrixOps
import Integral

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input
open Hom (Mat)

private theorem vec_map_eq {α : Type} (s : α → Bits) {u v : List α}
    (e : vec s u = vec s v) : u.map s = v.map s := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [vec] at e
  | cons a u ih =>
    cases v with
    | nil => simp [vec] at e
    | cons c v =>
      change true :: (digits (s a) ++ vec s u) = true :: (digits (s c) ++ vec s v) at e
      have h := congrArg takeDigits (List.cons.inj e).2
      rw [digits_read, digits_read] at h
      have hs := (Prod.mk.inj h).1
      have ht := (Prod.mk.inj (Prod.mk.inj h).2).1
      rw [List.map_cons, List.map_cons, hs, ih ht]

theorem mcode_inj {d w : ℕ} {X Y : Mat ℤ d} (hx : EntrySafe w X) (hy : EntrySafe w Y) :
    mcode w X = mcode w Y ↔ X = Y := by
  refine ⟨fun e => ?_, congrArg (mcode w)⟩
  unfold mcode gridCode at e
  have h := vec_map_eq id e
  simp only [List.map_id] at h
  ext i j
  have r := vec_map_eq (zcode w) (congrFun (List.ofFn_injective h) i)
  rw [List.map_ofFn, List.map_ofFn] at r
  exact (zcode_injective (hx i j) (hy i j)).mp (congrFun (List.ofFn_injective r) j)

private theorem value_eq {u v : Bits} (h : u.length = v.length) :
    WG.Bin.val u = WG.Bin.val v ↔ u = v := by
  refine ⟨fun e => ?_, congrArg WG.Bin.val⟩
  have eq := congrArg (fixed u.length) e
  rw [fixed_self, h, fixed_self] at eq
  exact eq

section Eval
variable {ι : Type} {b d w : ι → ℕ} {x v : ι → Bits}
  {X Y : (i : ι) → Mat ℤ (d i)}

theorem F.matrix_eq (a : F b x (fun i => mcode (w i) (X i)))
    (c : F b x (fun i => mcode (w i) (Y i)))
    (hx : ∀ i, EntrySafe (w i) (X i)) (hy : ∀ i, EntrySafe (w i) (Y i)) :
    F b x (fun i => [decide (X i = Y i)]) := by
  have len (i : ι) : (mcode (w i) (X i)).length = (mcode (w i) (Y i)).length := by
    simp only [mcode, grid_length]
  refine (a.binaryEq c len).congr fun i => ?_
  apply congrArg (fun t : Bool => [t])
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq,
    value_eq (len i), mcode_inj (hx i) (hy i)])

theorem F.mone (size : F b x (fun i => un (d i))) (cw : F b x (fun i => un (w i))) :
    F b x (fun i => mcode (w i) (1 : Mat ℤ (d i))) := by
  unfold mcode
  apply F.gridBuild size
  intro κ j p q u input row col
  have scale := cw.weaken j input
  refine ((row.natEq col).branch (scale.zconst 1) (scale.zconst 0)).congr fun i => ?_
  by_cases h : (p i).val = (q i).val <;> simp [Matrix.one_apply, Fin.ext_iff, h]

private theorem take_step {n k : ℕ} (X Y : Mat ℤ n) (v : Bits) (h : k < v.length) :
    integerValue (v.take k) X Y * (if (v.drop k).headD false then Y else X) =
      integerValue (v.take (k+1)) X Y := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_eq_append_getElem h]
  unfold integerValue
  rw [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_singleton]
  rfl

/-- The loop stores the product of the prefix already read and the unused suffix.
The state length estimate uses the grid dimensions, not a bound on the number
of available words. -/
theorem F.evalWord (word : F b x v) (a : F b x (fun i => mcode (w i) (X i)))
    (c : F b x (fun i => mcode (w i) (Y i))) (cw : F b x (fun i => un (w i)))
    (safe : ∀ i (p : Bits), p.length ≤ (v i).length → ∀ t : Bool,
      MulSafe (w i) (integerValue p (X i) (Y i)) (if t then Y i else X i)) :
    F b x (fun i => mcode (w i) (integerValue (v i) (X i) (Y i))) := by
  have size : F b x (fun i => un (d i)) := by
    unfold mcode at a
    exact a.gridLength
  let len := fun i => (v i).length
  let ix := fun j : Ix len => j.val.1
  let val := fun i k => integerValue ((v i).take k) (X i) (Y i)
  let V := fun i k => duo (mcode (w i) (val i k)) ((v i).drop k)
  have grid : Fits (subB b len) (fun j => mcode (w (ix j)) (val (ix j) j.val.2)) :=
    Fits.grid (cw.dst.number.sub ix) (size.dst.number.sub ix)
      (fun j r t => val (ix j) j.val.2 r t)
  have rest : Fits (subB b len) (fun j => (v (ix j)).drop j.val.2) :=
    Small.mono (word.dst.sub ix) (fun _ => by rw [List.length_drop]; exact Nat.sub_le ..)
  have finish : F b x (fun i => V i (len i)) := by
    refine word.length.scan (s:=V) ?_ (grid.duo rest) ?_
    · simpa only [V, val, List.take_zero, integerValue, List.map_nil, List.prod_nil,
        List.drop_zero] using (size.mone cw).pair word
    intro κ j k u lt input _ state
    unfold V at state
    let t := fun i => ((v (j i)).drop (k i)).headD false
    have chosen : F (fun i => b (j i)) u
        (fun i => mcode (w (j i)) (if t i then Y (j i) else X (j i))) := by
      refine (state.snd.head.branch (c.weaken j input) (a.weaken j input)).congr fun i => ?_
      unfold t
      split <;> rfl
    have step := state.fst.mmul chosen (cw.weaken j input)
      (fun i => safe (j i) ((v (j i)).take (k i)) (by rw [List.length_take]; exact min_le_right ..) (t i))
    refine (step.pair state.snd.tail).congr fun i => ?_
    unfold V val t
    rw [take_step _ _ _ (lt i), List.drop_eq_getElem_cons (lt i)]
    rfl
  refine finish.fst.congr fun i => ?_
  unfold val len
  rw [List.take_length]

end Eval

theorem rational_value {d : ℕ} (v : Bits) (X Y : Mat ℤ d) :
    rational (integerValue v X Y) = wordValue v (rational X) (rational Y) := by
  unfold integerValue wordValue
  induction v with
  | nil => exact map_one ((Int.castRingHom ℚ).mapMatrix)
  | cons t v ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, qmul, ih]
    cases t <;> rfl

theorem pair_decide {d : ℕ} (X Y : Mat ℤ d) :
    decide (integerValue (FastLaw.pair d).1 X Y = integerValue (FastLaw.pair d).2 X Y) =
      (let p := pairLaw (· * ·) d (B d - 1) (rational X) (rational Y)
       WG.Power.entriesEqual p.1 p.2) := by
  have inj : Function.Injective (rational (d:=d)) := by
    intro U V eq
    simpa only [numerator_q] using congrArg WG.Height.numerator eq
  apply Bool.eq_iff_iff.mpr
  dsimp only
  rw [decide_eq_true_eq, WG.Power.entriesEqual_iff, ← inj.eq_iff, rational_value, rational_value]
  exact FastLaw.realize (fun t => if t then rational Y else rational X)

/-- The short-word witnesses justify the bit bounds only. The program receives
the two integral representatives and the original instance, not these witnesses. -/
theorem F.testPair {ι : Type} {z : ι → Bits} {j : ι → Case}
    {X Y : (i : ι) → Mat ℚ (j i).d}
    (orig : F (fun i => (j i).credit) z (fun i => (j i).bits))
    (left : F (fun i => (j i).credit) z (fun i => rcode (j i).precision (X i)))
    (right : F (fun i => (j i).credit) z (fun i => rcode (j i).precision (Y i)))
    (hx : ∀ i, X i ∈ Hom.short (j i).J (N (j i).d+1))
    (hy : ∀ i, Y i ∈ Hom.short (j i).J (N (j i).d+1)) :
    F (fun i => (j i).credit) z (fun i =>
      [let p := pairLaw (· * ·) (j i).d (B (j i).d - 1) (X i) (Y i)
       WG.Power.entriesEqual p.1 p.2]) := by
  choose u hu eu using fun i => (j i).Jshort (hx i)
  choose v hv ev using fun i => (j i).Jshort (hy i)
  let U := fun i => integerWord (j i).A (u i)
  let V := fun i => integerWord (j i).A (v i)
  let w := fun i => (j i).precision
  let b := fun i => (j i).credit
  have a : F b z (fun i => mcode (w i) (U i)) :=
    left.congr fun i => by rw [rcode, eu i, numerator_q]
  have c : F b z (fun i => mcode (w i) (V i)) :=
    right.congr fun i => by rw [rcode, ev i, numerator_q]
  have cw := Case.prec.weaken j orig
  have safe (i : ι) (p : Bits) (hp : p.length ≤ L (j i).d) (t : Bool) :
      MulSafe (w i) (integerValue p (U i) (V i)) (if t then V i else U i) := by
    have h := eval_safe (j i).A (j i).hd (canonical_bits (j i).A).2
      (u i) (v i) (hu i) (hv i)
    apply eval_mul_safe h (j i).Jwide (Or.inr ⟨p, hp, rfl⟩)
    cases t
    · exact Or.inl ⟨u i, hu i, rfl⟩
    · exact Or.inl ⟨v i, hv i, rfl⟩
  have run (p : ι → Bits) (words : F b z p) (len : ∀ i, (p i).length = L (j i).d) :
      F b z (fun i => mcode (w i) (integerValue (p i) (U i) (V i))) ∧
      ∀ i, EntrySafe (w i) (integerValue (p i) (U i) (V i)) :=
    ⟨words.evalWord a c cw (fun i q h => safe i q (h.trans (len i).le)),
      fun i => (safe i (p i) (len i).le false).left⟩
  have law := (Case.decode.trans Case.law).weaken j orig
  unfold words at law
  obtain ⟨l,sl⟩ := run (fun i => (FastLaw.pair (j i).d).1)
    law.fst (fun i => (pair_spec _).2.2.2.1)
  obtain ⟨r,sr⟩ := run (fun i => (FastLaw.pair (j i).d).2)
    law.snd (fun i => (pair_spec _).2.2.2.2)
  refine (l.matrix_eq r sl sr).congr fun i => ?_
  rw [eu i, ev i]
  exact congrArg (fun t : Bool => [t]) (pair_decide (U i) (V i))

#print axioms mcode_inj
#print axioms F.matrix_eq
#print axioms F.mone
#print axioms F.evalWord
#print axioms rational_value
#print axioms pair_decide
#print axioms F.testPair
end FastLaw.TM
