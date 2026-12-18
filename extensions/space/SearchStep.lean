import SearchKeys

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen Hom FastLaw.Residue

variable {J : Type} {u v : J → Bits}

theorem initial_step (j : J → Case)
    (input : F (fun i => (j i).pay) u (fun i => (j i).bits))
    (a : F (fun i => (j i).pay) u v)
    (len : ∀ i, (v i).length = count (j i)) :
    F (fun i => (j i).pay) u (fun i => finishNode (.inl (j i)) (v i)) := by
  let q := fun i => chosen (j i) (v i)
  let _ : ∀ i, NeZero (q i) := fun i => nonzero ((j i).mod_lower _)
  have lo (i : J) : 2 ≤ q i := (j i).mod_lower _
  have hi (i : J) : q i ≤ limit (j i) := (j i).mod_upper _
  have hw := fun i => (j i).width_ok _ (hi i)
  have c := a.takeBits (Case.paySlots.weaken j input)
  have cq : F (fun i => (j i).pay) u (fun i => fixed (j i).roomBits (q i)) := by
    apply Case.payMod input c
    intro i
    simp only [List.length_take,len,count]
    omega
  obtain ⟨x,y⟩ := read_pair input a len cq lo hi
  have testP := F.zmlaw x y (Case.payDim.weaken j input)
    (Case.payRoom.weaken j input) cq (fun i => (j i).hd) lo hw
  have k := power_run.weaken j input
  exact makeJoin testP (makeKey input cq k x lo hi (fun _ => le_rfl))
    (makeKey input cq k y lo hi (fun _ => le_rfl))

theorem inner_step (r : J → Goal)
    (input : F (fun i => (r i).data.pay) u (fun i => (r i).data.bits))
    (inst : F (fun i => (r i).data.pay) u (fun i => code (r i)))
    (a : F (fun i => (r i).data.pay) u v)
    (len : ∀ i, (v i).length = count (r i).data) :
    F (fun i => (r i).data.pay) u (fun i => finishNode (.inr (r i)) (v i)) := by
  let j := fun i => (r i).data
  let q := fun i => (r i).q
  let _ : ∀ i, NeZero (q i) := fun i => nonzero (r i).lo
  have lo (i : J) : 2 ≤ q i := (r i).lo
  have hi (i : J) : q i ≤ limit (j i) := (r i).hi
  have hw := fun i => (j i).width_ok _ (hi i)
  unfold code duo at inst
  have cq := inst.fst
  have level := inst.snd.fst
  have target := inst.snd.snd
  have cw := Case.payRoom.weaken j input
  obtain ⟨x,y⟩ := read_pair input a len cq lo hi
  have leaf := Case.payLeaf input target cw cq lo hw (fun i => (j i).mag_ok)
  have eq := F.zmeq x target lo hw
  have prod := F.zmeq (F.zmmul x y cw cq lo hw) target lo hw
  have cf : F (fun i => (j i).pay) u (fun i => [factor (r i) (v i)]) := by
    refine (eq.branch (F.const input.src [true]) prod).congr fun i => ?_
    unfold factor
    dsimp only
    cases decide (first (j i) (q i) (v i) = (r i).X) <;> rfl
  have k := level.minus (n:=fun _ => 1) (F.const input.src (un 1))
  have ok := fun i => (Nat.sub_le (r i).k 1).trans (r i).ok
  have step := makeJoin cf (makeKey input cq k x lo hi ok) (makeKey input cq k y lo hi ok)
  have tipP := (F.const input.src [false]).append leaf
  refine ((level.natEq (n:=fun _ => 0) (F.const input.src (un 0))).branch tipP step).congr ?_
  intro i
  rw [finishNode]
  by_cases e : (r i).k = 0
  · simp only [e,decide_true,ite_true]
    simp only [accept,e]
    rfl
  simp only [e,decide_false,Bool.false_eq_true,ite_false]
  rfl

#print axioms initial_step
#print axioms inner_step
end FastLaw.TM.Search
