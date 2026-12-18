import SlimGame

namespace FastLaw.TM.Slim
open WG.Bin (val bit)
open FastLaw.Residue

private theorem sep_mod {u v : List Bool} {l : ℕ} (a : u.length = l)
    (b : v.length = l) (h : u ≠ v) :
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ 2*(l+2) ∧ (val u : ZMod q) ≠ (val v : ZMod q) := by
  let X : Hom.Mat ℤ 1 := fun _ _ => val u
  let Y : Hom.Mat ℤ 1 := fun _ _ => val v
  have hx (r c) : (X r c).natAbs ≤ 2^l := by
    simp only [X,Int.natAbs_natCast,←a]
    exact (WG.Bin.val_lt _).le
  have hy (r c) : (Y r c).natAbs ≤ 2^l := by
    simp only [Y,Int.natAbs_natCast,←b]
    exact (WG.Bin.val_lt _).le
  have ne : X ≠ Y := by
    intro eq
    have e := congrArg (fun z : Hom.Mat ℤ 1 => (z 0 0).natAbs) eq
    simp only [X,Y,Int.natAbs_natCast] at e
    have t := congrArg (fixed l) e
    rw [← a,fixed_self,a,← b,fixed_self] at t
    exact h t
  obtain ⟨q,lo,hi,diff⟩ := small_mod hx hy ne
  refine ⟨q,lo,hi,fun eq => diff ?_⟩
  ext r c
  change ((val u : ℤ) : ZMod q) = ((val v : ℤ) : ZMod q)
  simpa only [Int.cast_natCast] using eq

variable {d q : ℕ}

private def digitMat (q : ℕ) (a b : Fin d) (t : Bool) : Hom.Mat (ZMod q) d :=
  fun r c => (if r = a ∧ c = a then 2 else 0) +
    (if r = a ∧ c = b then (bit t : ZMod q) else 0) +
    (if r = b ∧ c = b then 1 else 0)

private theorem digit_eval (a b : Fin d) (ne : a ≠ b) (w : List Bool) :
    let P := value w (digitMat q a b false) (digitMat q a b true)
    P a b = (val w : ZMod q) ∧ P b b = 1 := by
  induction w with
  | nil => simp [value,ne,val]
  | cons t w ih =>
    let M := value w (digitMat q a b false) (digitMat q a b true)
    change M a b = (val w : ZMod q) ∧ M b b = 1 at ih
    have e : value (t::w) (digitMat q a b false) (digitMat q a b true) =
        digitMat q a b t * M := by cases t <;> simp [value,M]
    dsimp only
    rw [e]
    simp [Matrix.mul_apply,digitMat,ne,ne.symm,add_mul,ite_mul,Finset.sum_add_distrib,
      ih.1,ih.2,WG.Bin.val,add_comm]

/-- This is a witness to disagreement at the root test alone.
The matrices are not required to be reachable from the input generators. -/
theorem witness (i : Case) (hd : 2 ≤ i.d) :
    ∃ q : ℕ, 2 ≤ q ∧ q ≤ Residue.limit i ∧ ∃ X Y : Hom.Mat (ZMod q) i.d,
      X ≠ 0 ∧ (Residue.compact X Y).1 ≠ (Residue.compact X Y).2 := by
  obtain ⟨_,_,ne,lu,lv⟩ := pair_spec i.d
  obtain ⟨m,lo,hi,diff⟩ := sep_mod lu lv ne
  let _ := nonzero lo
  have len : L i.d ≤ 2^(24*i.d^3)*(i.bits.length+1) := by
    have h : i.d ≤ i.d^3 := Nat.le_self_pow (by decide) _
    exact (L_tight i.d i.hd).trans ((Nat.pow_le_pow_right (by decide) (by omega :
      6*i.d-1 ≤ 24*i.d^3)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  let a : Fin i.d := ⟨0,by omega⟩
  let b : Fin i.d := ⟨1,by omega⟩
  have e : a ≠ b := by simp [a,b,Fin.ext_iff]
  refine ⟨m,lo,by unfold limit;omega,digitMat m a b false,digitMat m a b true,?_,?_⟩
  · intro eq
    have z := congrArg (fun M : Hom.Mat (ZMod m) i.d => M b b) eq
    simp [digitMat,e.symm] at z
    exact (by simpa [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt lo] using
      congrArg ZMod.val z)
  rw [compact_eq]
  intro eq
  apply diff
  exact (digit_eval (q:=m) a b e (pair i.d).1).1.symm.trans
    ((congrArg (fun M : Hom.Mat (ZMod m) i.d => M a b) eq).trans
      (digit_eval (q:=m) a b e (pair i.d).2).1)

#print axioms witness
end FastLaw.TM.Slim
