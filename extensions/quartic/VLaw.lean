import VMod
import VExponent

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

theorem V.zmPower (a : V b x (fun i => zmcode (w i) (X i)))
    (ex : V b x v) (cd : V b x (fun i => un (d i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmcode (w i) (X i ^ val (v i))) := by
  let A := fun i k => X i ^ val ((v i).take k)
  let T := fun i (k : ℕ) => X i ^ (2^k : ℕ)
  let stateFn := fun i k => duo (zmcode (w i) (A i k))
    (duo (zmcode (w i) (T i k)) ((v i).drop k))
  let len := fun i => (v i).length
  let ix := fun j : Ix len => j.val.1
  have fitA := GridRoom.mod ((GridRoom.fromMod a.dst).sub ix)
    (q:=fun j => q (ix j)) (fun j => A (ix j) j.val.2)
  have fitT := GridRoom.mod ((GridRoom.fromMod a.dst).sub ix)
    (q:=fun j => q (ix j)) (fun j => T (ix j) j.val.2)
  have rest : Sized (subB b len) (fun j => (v (ix j)).drop j.val.2) :=
    Lin.mono (ex.dst.sub ix) (fun _ => by rw [List.length_drop]; exact Nat.sub_le ..)
  have finish : V b x (fun i => stateFn i (len i)) := by
    refine ex.length.scan (s:=stateFn) ?_ (fitA.duo (fitT.duo rest)) ?_
    · simpa only [stateFn,A,T,List.take_zero,val,pow_zero,pow_one,List.drop_zero] using
        (V.zmone (q:=q) cd cw hq (GridRoom.fromMod a.dst) hw).pair (a.pair ex)
    intro κ j k u lt input _ state
    unfold stateFn at state
    have r := cw.weaken j input
    have s := cq.weaken j input
    have mult := V.zmmul state.fst state.snd.fst r s (fun i => hq (j i)) (fun i => hw (j i))
    have sqr := V.zmmul state.snd.fst state.snd.fst r s (fun i => hq (j i)) (fun i => hw (j i))
    have pick := state.snd.snd.head.branch mult state.fst
    refine (pick.pair (sqr.pair state.snd.snd.tail)).congr fun i => ?_
    unfold stateFn A T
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

theorem Sized.zmPair (h : GridRoom b d w)
    (p : (i : ι) → Mat (ZMod (q i)) (d i) × Mat (ZMod (q i)) (d i)) :
    Sized b (fun i => FastLaw.TM.zmPair (w i) (p i)) :=
  (GridRoom.mod h (fun i => (p i).1)).duo (GridRoom.mod h (fun i => (p i).2))

theorem V.zmPrepared (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i))) (cd : V b x (fun i => un (d i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmPair (w i) (prepare (· * ·) (d i) (X i) (Y i))) := by
  let prep := fun i k => prepare (· * ·) k (X i) (Y i)
  let ix := fun j : Ix d => j.val.1
  have fits := Sized.zmPair ((GridRoom.fromMod a.dst).sub ix)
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

theorem V.zmSwaps (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i))) (cd : V b x (fun i => un (d i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmPair (w i) (WG.Law.swaps (· * ·) (d i) (X i) (Y i))) := by
  let sw := fun i k => WG.Law.swaps (· * ·) k (X i) (Y i)
  let ix := fun j : Ix d => j.val.1
  have fits := Sized.zmPair ((GridRoom.fromMod a.dst).sub ix)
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
theorem V.zmCompact (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i))) (cd : V b x (fun i => un (d i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 2 ≤ q i)
    (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => zmPair (w i) (Residue.compact (X i) (Y i))) := by
  have pre := a.zmPrepared c cd cw cq hq hw
  unfold zmPair at pre
  have ex := cd.binaryPeriod hd
  have first := pre.fst.zmPower ex cd cw cq hq hw
  have second := pre.snd.zmPower ex cd cw cq hq hw
  refine (first.zmSwaps second cd cw cq hq hw).congr fun i => ?_
  rw [Residue.compact,Residue.Four.program_run,pairLaw]
  simp only [fixed_exact (B_room _ (hd i)),Residue.Four.positive_pow,
    Nat.sub_add_cancel (Bpos (d i))]

theorem V.zmlaw (a : V b x (fun i => zmcode (w i) (X i)))
    (c : V b x (fun i => zmcode (w i) (Y i))) (cd : V b x (fun i => un (d i)))
    (cw : V b x (fun i => un (w i))) (cq : V b x (fun i => fixed (w i) (q i)))
    (hd : ∀ i, 0 < d i) (hq : ∀ i, 2 ≤ q i)
    (hw : ∀ i, (q i).size + (q i).size + (d i).size + 4 ≤ w i) :
    V b x (fun i => [decide ((Residue.compact (X i) (Y i)).1 ≠
      (Residue.compact (X i) (Y i)).2)]) := by
  have pair := a.zmCompact c cd cw cq hd hq hw
  unfold zmPair at pair
  have eq := pair.fst.zmeq pair.snd hq hw
  refine (eq.branch (V.const a.src [false]) (V.const a.src [true])).congr fun i => ?_
  by_cases h : (Residue.compact (X i) (Y i)).1 = (Residue.compact (X i) (Y i)).2 <;> simp [h]

#print axioms V.zmPower
#print axioms Sized.zmPair
#print axioms V.zmPrepared
#print axioms V.zmSwaps
#print axioms V.zmCompact
#print axioms V.zmlaw
end FastLaw.TM
