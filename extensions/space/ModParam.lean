import ModBounds

namespace FastLaw.TM
open WG.Tape WG.Gen
open WG.Bin (val)

/-- Only the exponent is a unary loop count. Powers are held in binary. -/
theorem F.twoPower {ι : Type} {b n w : ι → ℕ} {x : ι → Bits}
    (cn : F b x (fun i => un (n i))) (cw : F b x (fun i => un (w i))) :
    F b x (fun i => fixed (w i) (2^n i)) := by
  refine cn.scan (s:=fun i k => fixed (w i) (2^k)) ?_ ?_ ?_
  · simpa only [pow_zero,show val [true] = 1 from rfl] using (F.const cn.src [true]).toFixed cw
  · exact (cw.dst.number.sub (fun a : Ix n => a.val.1)).mono fun _ => (fixed_length _ _).le
  intro κ j k u _ _ _ state
  refine (state.binaryProd (F.const state.src [false,true])).congr fun i => ?_
  rw [fixed_length,fixed_val,show val [false,true] = 2 from rfl,
      ← fixed_mod _ (_ * _),Nat.mod_mul_mod,pow_succ,fixed_mod]

namespace Case

private theorem tight_limit (i : Case) : Residue.limit i < 2^i.roomBits := by
  have le : (Residue.limit i).size ≤ i.slots := Residue.modulus_size i le_rfl
  exact Nat.size_le.mp (by unfold roomBits; omega)

theorem payLimit : F pay bits (fun i => fixed i.roomBits (Residue.limit i)) := by
  have cube := (payDim.mul payDim).mul payDim
  have exponent : F pay bits (fun i => un (24*i.d^3)) := by
    refine (F.mul (m:=fun _ => 24) (F.const payFits (un 24)) cube).congr fun i => ?_
    simp only [pow_succ,pow_zero,one_mul]
  let t := fun i : Case => i.pay + 1
  let e := fun i : Case => 2^(24*i.d^3)
  have reserve (i : Case) : 2*(e i * t i + 2) < 2^i.roomBits := tight_limit i
  have mul (i : Case) : e i * t i < 2^i.roomBits := by have := reserve i; omega
  have te (i : Case) : t i < 2^i.roomBits :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by dsimp [e]; positivity)) (mul i)
  have ee (i : Case) : e i < 2^i.roomBits :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (mul i)
  have ce := exponent.twoPower payRoom
  have ct : F pay bits (fun i => fixed i.roomBits (t i)) :=
    ((F.refl payFits).length.add (n:=fun _ => 1)
    (F.const payFits (un 1))).countFixed payRoom te
  have prod : F pay bits (fun i => fixed i.roomBits (e i * t i)) := by
    refine (ce.binaryProd ct).congr fun i => ?_
    rw [fixed_length, fixed_exact (ee i), fixed_exact (te i)]
  have two (i : Case) : 2 < 2^i.roomBits := by have := reserve i; omega
  have twice := F.countFixed (n:=fun _ => 2) (F.const payFits (un 2)) payRoom two
  have sum : F pay bits (fun i => fixed i.roomBits (e i * t i + 2)) := by
    refine (prod.binaryAdd twice (by intro; simp)).congr fun i => ?_
    rw [fixed_length, fixed_exact (mul i), fixed_exact (two i)]
  refine (twice.binaryProd sum).congr fun i => ?_
  have hi : e i * t i + 2 < 2^i.roomBits := by have := reserve i; omega
  rw [fixed_length, fixed_exact hi, fixed_exact (two i)]
  rfl

theorem payMod {ι : Type} {j : ι → Case} {u v : ι → Bits}
    (input : F (fun i => (j i).pay) u (fun i => (j i).bits))
    (a : F (fun i => (j i).pay) u v) (len : ∀ i, (v i).length = (j i).slots) :
    F (fun i => (j i).pay) u (fun i => fixed (j i).roomBits ((j i).modulus (v i))) := by
  have room := payRoom.weaken j input
  have ct := a.toFixed room
  have low (i : ι) : 2 < 2^(j i).roomBits := by
    have le := tight_limit (j i)
    unfold Residue.limit at le
    omega
  have small (i : ι) : val (v i) < 2^(j i).roomBits := by
    have hv := WG.Bin.val_lt (v i)
    rw [len] at hv
    exact hv.trans_le (Nat.pow_le_pow_right (by decide) (by unfold roomBits; omega))
  have two := F.countFixed (n:=fun _ => 2) (F.const input.src (un 2)) room low
  have below := ct.binaryLess two (by intro; simp)
  have above := (payLimit.weaken j input).binaryLess ct (by intro; simp)
  refine (below.branch two (above.branch two ct)).congr fun i => ?_
  simp only [fixed_exact (small i),fixed_exact (low i),fixed_exact (tight_limit (j i)),
    decide_eq_true_eq,modulus]
  split_ifs <;> first | rfl | omega

#print axioms F.twoPower
#print axioms payLimit
#print axioms payMod
end Case
end FastLaw.TM
