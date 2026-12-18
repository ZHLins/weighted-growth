import LawExponent
import ModArith

namespace FastLaw.TM
open WG.Tape WG.Gen
open Hom (Mat)
open WG.Bin (val bit)

variable {ι : Type} {x v : ι → Bits} {b d q w : ι → ℕ}
  {X Y : (i : ι) → Mat (ZMod (q i)) (d i)}

private theorem val_more (v : Bits) (j : ℕ) (h : j < v.length) :
    val (v.take (j+1)) =
      val (v.take j) + 2^j * bit ((v.drop j).headD false) := by
  induction j generalizing v with
  | zero =>
    cases v with
    | nil => simp at h
    | cons a v => simp [val]
  | succ j ih =>
    cases v with
    | nil => simp at h
    | cons a v =>
      simp only [List.take_succ_cons, List.drop_succ_cons, val, ih v (by simpa using h)]
      ring

private theorem pow_more {M : Type} [Monoid M] (X : M) (v : Bits) (j : ℕ) (h : j < v.length) :
    (if (v.drop j).headD false then X ^ val (v.take j) * X ^ (2^j : ℕ)
      else X ^ val (v.take j)) = X ^ val (v.take (j+1)) := by
  rw [val_more v j h]
  cases (v.drop j).headD false <;> simp [bit,pow_add]

theorem F.zmPower (a : F b x (fun i => zmcode (w i) (X i)))
    (ex : F b x v) (cd : F b x (fun i => un (d i)))
    (cw : F b x (fun i => un (w i))) (cq : F b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    F b x (fun i => zmcode (w i) (X i ^ val (v i))) := by
  let A := fun i k => X i ^ val ((v i).take k)
  let T := fun i (k : ℕ) => X i ^ (2^k : ℕ)
  let V := fun i k => duo (zmcode (w i) (A i k))
    (duo (zmcode (w i) (T i k)) ((v i).drop k))
  let len := fun i => (v i).length
  let ix := fun j : Ix len => j.val.1
  have fitA := Fits.zmcode (cw.dst.number.sub ix) (cd.dst.number.sub ix)
    (q:=fun j => q (ix j)) (fun j => A (ix j) j.val.2)
  have fitT := Fits.zmcode (cw.dst.number.sub ix) (cd.dst.number.sub ix)
    (q:=fun j => q (ix j)) (fun j => T (ix j) j.val.2)
  have rest : Fits (subB b len) (fun j => (v (ix j)).drop j.val.2) :=
    Small.mono (ex.dst.sub ix) (fun _ => by rw [List.length_drop]; exact Nat.sub_le ..)
  have finish : F b x (fun i => V i (len i)) := by
    refine ex.length.scan (s:=V) ?_ (fitA.duo (fitT.duo rest)) ?_
    · simpa only [V,A,T,List.take_zero,val,pow_zero,pow_one,List.drop_zero] using
        (F.zmone (q:=q) cd cw hq hw).pair (a.pair ex)
    intro κ j k u lt input _ state
    unfold V at state
    have r := cw.weaken j input
    have s := cq.weaken j input
    have mult := F.zmmul state.fst state.snd.fst r s (fun i => hq (j i)) (fun i => hw (j i))
    have sqr := F.zmmul state.snd.fst state.snd.fst r s (fun i => hq (j i)) (fun i => hw (j i))
    have pick := state.snd.snd.head.branch mult state.fst
    refine (pick.pair (sqr.pair state.snd.snd.tail)).congr fun i => ?_
    unfold V A T
    rw [← pow_more _ _ _ (lt i), pow_succ (2:ℕ), pow_mul, sq,
      List.drop_eq_getElem_cons (lt i)]
    split <;> rfl
  refine finish.fst.congr fun i => ?_
  unfold A len
  rw [List.take_length]

private theorem prepare_step {M : Type} [Monoid M] (x y : M) (n : ℕ) :
    prepare (· * ·) (n+1) x y =
      let r := prepare (· * ·) n x y
      (r.1 * (r.1 * r.2 * r.1), r.1 * r.2 * r.1 * r.1) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [prepare_next]; exact ih _ _

private theorem swap_step {M : Type} [Monoid M] (x y : M) (n : ℕ) :
    WG.Law.swaps (· * ·) (n+1) x y =
      let r := WG.Law.swaps (· * ·) n x y
      (r.1 * r.2, r.2 * r.1) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => rw [WG.Law.swaps]; exact ih _ _

def zmPair {q d : ℕ} (w : ℕ) (p : Mat (ZMod q) d × Mat (ZMod q) d) : Bits :=
  duo (zmcode w p.1) (zmcode w p.2)

theorem Fits.zmPair (h : Small b w) (sz : Small b d)
    (p : (i : ι) → Mat (ZMod (q i)) (d i) × Mat (ZMod (q i)) (d i)) :
    Fits b (fun i => FastLaw.TM.zmPair (w i) (p i)) :=
  (Fits.zmcode h sz (fun i => (p i).1)).duo (Fits.zmcode h sz (fun i => (p i).2))

theorem F.zmPrepared (a : F b x (fun i => zmcode (w i) (X i)))
    (c : F b x (fun i => zmcode (w i) (Y i))) (cd : F b x (fun i => un (d i)))
    (cw : F b x (fun i => un (w i))) (cq : F b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    F b x (fun i => zmPair (w i) (prepare (· * ·) (d i) (X i) (Y i))) := by
  let prep := fun i k => prepare (· * ·) k (X i) (Y i)
  let ix := fun j : Ix d => j.val.1
  have fits := Fits.zmPair (cw.dst.number.sub ix) (cd.dst.number.sub ix)
    (fun j => prep (ix j) j.val.2)
  refine cd.scan (s:=fun i k => zmPair (w i) (prep i k)) (a.pair c) fits ?_
  intro κ j k u _ input _ state
  unfold zmPair at state
  have r := cw.weaken j input
  have s := cq.weaken j input
  have ht := fun i => hq (j i)
  have hu := fun i => hw (j i)
  have t := (state.fst.zmmul state.snd r s ht hu).zmmul state.fst r s ht hu
  simp only [prep,prepare_step]
  exact (state.fst.zmmul t r s ht hu).pair (t.zmmul state.fst r s ht hu)

theorem F.zmSwaps (a : F b x (fun i => zmcode (w i) (X i)))
    (c : F b x (fun i => zmcode (w i) (Y i))) (cd : F b x (fun i => un (d i)))
    (cw : F b x (fun i => un (w i))) (cq : F b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    F b x (fun i => zmPair (w i) (WG.Law.swaps (· * ·) (d i) (X i) (Y i))) := by
  let sw := fun i k => WG.Law.swaps (· * ·) k (X i) (Y i)
  let ix := fun j : Ix d => j.val.1
  have fits := Fits.zmPair (cw.dst.number.sub ix) (cd.dst.number.sub ix)
    (fun j => sw (ix j) j.val.2)
  refine cd.scan (s:=fun i k => zmPair (w i) (sw i k)) (a.pair c) fits ?_
  intro κ j k u _ input _ state
  unfold zmPair at state
  have r := cw.weaken j input
  have s := cq.weaken j input
  have ht := fun i => hq (j i)
  have hu := fun i => hw (j i)
  simp only [sw,swap_step]
  exact (state.fst.zmmul state.snd r s ht hu).pair (state.snd.zmmul state.fst r s ht hu)

/-- This computation uses only polynomial-size grids, a binary exponent
and unary loops of length at most five times the dimension. -/
theorem F.zmCompact (a : F b x (fun i => zmcode (w i) (X i)))
    (c : F b x (fun i => zmcode (w i) (Y i))) (cd : F b x (fun i => un (d i)))
    (cw : F b x (fun i => un (w i))) (cq : F b x (fun i => fixed (w i) (q i)))
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 2 ≤ q i)
    (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    F b x (fun i => zmPair (w i) (Residue.compact (X i) (Y i))) := by
  have pre := a.zmPrepared c cd cw cq hq hw
  unfold zmPair at pre
  have ex := cd.binaryPeriod hd
  have first := pre.fst.zmPower ex cd cw cq hq hw
  have second := pre.snd.zmPower ex cd cw cq hq hw
  refine (first.zmSwaps second cd cw cq hq hw).congr fun i => ?_
  rw [Residue.compact,Residue.Four.program_run,pairLaw]
  simp only [fixed_exact (B_room _ (hd i)),Residue.Four.positive_pow,
    Nat.sub_add_cancel (Bpos (d i))]

theorem F.zmlaw (a : F b x (fun i => zmcode (w i) (X i)))
    (c : F b x (fun i => zmcode (w i) (Y i))) (cd : F b x (fun i => un (d i)))
    (cw : F b x (fun i => un (w i))) (cq : F b x (fun i => fixed (w i) (q i)))
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 2 ≤ q i)
    (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    F b x (fun i => [decide ((Residue.compact (X i) (Y i)).1 ≠
      (Residue.compact (X i) (Y i)).2)]) := by
  have pair := a.zmCompact c cd cw cq hd hq hw
  unfold zmPair at pair
  have eq := pair.fst.zmeq pair.snd hq hw
  refine (eq.branch (F.const a.src [false]) (F.const a.src [true])).congr fun i => ?_
  by_cases h : (Residue.compact (X i) (Y i)).1 = (Residue.compact (X i) (Y i)).2 <;> simp [h]

#print axioms F.zmPower
#print axioms Fits.zmPair
#print axioms F.zmPrepared
#print axioms F.zmSwaps
#print axioms F.zmCompact
#print axioms F.zmlaw
end FastLaw.TM
