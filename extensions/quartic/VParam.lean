import VLeaf

namespace FastLaw.TM
open WG.Tape WG.Gen
open WG.Bin (val)

/-- Only the exponent is a unary loop count. Powers are held in binary. -/
theorem V.twoPower {ι : Type} {b n w : ι → ℕ} {x : ι → Bits}
    (cn : V b x (fun i => un (n i))) (cw : V b x (fun i => un (w i))) :
    V b x (fun i => fixed (w i) (2^n i)) := by
  refine cn.scan (s:=fun i k => fixed (w i) (2^k)) ?_ ?_ ?_
  · simpa only [pow_zero,show val [true] = 1 from rfl] using (V.const cn.src [true]).toFixed cw
  · exact (cw.dst.number.sub (fun a : Ix n => a.val.1)).mono fun _ => (fixed_length _ _).le
  intro κ j k u _ _ _ state
  refine (state.binaryProd (V.const state.src [false,true])).congr fun i => ?_
  rw [fixed_length,fixed_val,show val [false,true] = 2 from rfl,
      ← fixed_mod _ (_ * _),Nat.mod_mul_mod,pow_succ,fixed_mod]

namespace Case

theorem localSlots : V budget bits (fun i => un i.slots) := by
  have cube := (localDim.mul localDim grid_big.sq).mul localDim cubeFits
  have scale := V.const rawFits (un 24)
  have three := V.const rawFits (un 3)
  refine ((((V.mul (m:=fun _ => 24) scale cube (cubeFits.scale 24)).add (V.refl rawFits).length).add
    (n:=fun _ => 3) three)).congr fun i => ?_
  simp only [slots,pay,pow_succ,pow_zero,one_mul]

theorem localRoom : V budget bits (fun i => un i.roomBits) := by
  have twice := V.mul (m:=fun _ => 2) (V.const rawFits (un 2)) localSlots (localSlots.dst.number.scale 2)
  exact (((twice.add localDim).add localMag).add (n:=fun _ => 8) (V.const rawFits (un 8)))


theorem localThin : V budget bits (fun i => un i.thin) := by
  have twice := V.mul (m:=fun _ => 2) (V.const rawFits (un 2)) localSlots (localSlots.dst.number.scale 2)
  exact ((twice.add localDim).add (n:=fun _ => 8) (V.const rawFits (un 8)))

private theorem thin_limit (i : Case) : Residue.limit i < 2^i.thin := by
  have le : (Residue.limit i).size ≤ i.slots := Residue.modulus_size i le_rfl
  exact Nat.size_le.mp (by unfold thin; omega)

theorem localLimit : V budget bits (fun i => fixed i.thin (Residue.limit i)) := by
  have cube := (localDim.mul localDim grid_big.sq).mul localDim cubeFits
  have exponent : V budget bits (fun i => un (24*i.d^3)) := by
    refine (V.mul (m:=fun _ => 24) (V.const rawFits (un 24)) cube (cubeFits.scale 24)).congr fun i => ?_
    simp only [pow_succ,pow_zero,one_mul]
  let t := fun i : Case => i.pay + 1
  let e := fun i : Case => 2^(24*i.d^3)
  have reserve (i : Case) : 2*(e i * t i + 2) < 2^i.thin := thin_limit i
  have mul (i : Case) : e i * t i < 2^i.thin := by have := reserve i; omega
  have te (i : Case) : t i < 2^i.thin :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by dsimp [e]; positivity)) (mul i)
  have ee (i : Case) : e i < 2^i.thin :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (mul i)
  have ce := exponent.twoPower localThin
  have ct : V budget bits (fun i => fixed i.thin (t i)) :=
    ((V.refl rawFits).length.add (n:=fun _ => 1)
    (V.const rawFits (un 1))).countFixed localThin te
  have prod : V budget bits (fun i => fixed i.thin (e i * t i)) := by
    refine (ce.binaryProd ct).congr fun i => ?_
    rw [fixed_length, fixed_exact (ee i), fixed_exact (te i)]
  have two (i : Case) : 2 < 2^i.thin := by have := reserve i; omega
  have twice := V.countFixed (n:=fun _ => 2) (V.const rawFits (un 2)) localThin two
  have sum : V budget bits (fun i => fixed i.thin (e i * t i + 2)) := by
    refine (prod.binaryAdd twice (by intro; simp)).congr fun i => ?_
    rw [fixed_length, fixed_exact (mul i), fixed_exact (two i)]
  refine (twice.binaryProd sum).congr fun i => ?_
  have hi : e i * t i + 2 < 2^i.thin := by have := reserve i; omega
  rw [fixed_length, fixed_exact hi, fixed_exact (two i)]
  rfl

theorem localMod {ι : Type} {j : ι → Case} {u v : ι → Bits}
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (a : V (fun i => (j i).budget) u v) (len : ∀ i, (v i).length = (j i).slots) :
    V (fun i => (j i).budget) u (fun i => fixed (j i).thin ((j i).modulus (v i))) := by
  have room := localThin.weaken j input
  have ct := a.toFixed room
  have low (i : ι) : 2 < 2^(j i).thin := by
    have le := thin_limit (j i)
    unfold Residue.limit at le
    omega
  have small (i : ι) : val (v i) < 2^(j i).thin := by
    have hv := WG.Bin.val_lt (v i)
    rw [len] at hv
    exact hv.trans_le (Nat.pow_le_pow_right (by decide) (by unfold thin; omega))
  have two := V.countFixed (n:=fun _ => 2) (V.const input.src (un 2)) room low
  have below := ct.binaryLess two (by intro; simp)
  have above := (localLimit.weaken j input).binaryLess ct (by intro; simp)
  refine (below.branch two (above.branch two ct)).congr fun i => ?_
  simp only [fixed_exact (small i),fixed_exact (low i),fixed_exact (thin_limit (j i)),
    decide_eq_true_eq,modulus]
  split_ifs <;> first | rfl | omega

#print axioms V.twoPower
#print axioms localLimit
#print axioms localMod
end Case
end FastLaw.TM
