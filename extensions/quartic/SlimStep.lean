import SlimKeys

namespace FastLaw.TM.Slim
open FastLaw.TM.Search (Game fork tip)
open WG.Tape WG.Input WG.Gen Hom FastLaw.Residue

variable {J : Type} {u v : J → Bits}

theorem initial_step (j : J → Case)
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (a : V (fun i => (j i).budget) u v)
    (len : ∀ i, (v i).length = count (j i)) :
    V (fun i => (j i).budget) u (fun i => finishNode (.inl (j i)) (v i)) := by
  let q := fun i => chosen (j i) (v i)
  let _ : ∀ i, NeZero (q i) := fun i => nonzero ((j i).mod_lower _)
  have lo (i : J) : 2 ≤ q i := (j i).mod_lower _
  have hi (i : J) : q i ≤ limit (j i) := (j i).mod_upper _
  have hw := fun i => (j i).thin_ok _ (hi i)
  have c := a.takeBits (Case.localSlots.weaken j input)
  have cq : V (fun i => (j i).budget) u (fun i => fixed (j i).thin (q i)) := by
    apply Case.localMod input c
    intro i
    simp only [List.length_take,len,count]
    omega
  obtain ⟨x,y⟩ := read_pair input a len cq lo hi
  have testP := V.zmlaw x y (Case.localDim.weaken j input)
    (Case.localThin.weaken j input) cq (fun i => (j i).hd) lo hw
  have k := power_run.weaken j input
  exact makeJoin testP (makeKey input cq k x lo hi (fun _ => le_rfl))
    (makeKey input cq k y lo hi (fun _ => le_rfl))

theorem inner_step (r : J → Goal)
    (input : V (fun i => (r i).data.budget) u (fun i => (r i).data.bits))
    (inst : V (fun i => (r i).data.budget) u (fun i => code (r i)))
    (a : V (fun i => (r i).data.budget) u v)
    (len : ∀ i, (v i).length = count (r i).data) :
    V (fun i => (r i).data.budget) u (fun i => finishNode (.inr (r i)) (v i)) := by
  let j := fun i => (r i).data
  let q := fun i => (r i).q
  let _ : ∀ i, NeZero (q i) := fun i => nonzero (r i).lo
  have lo (i : J) : 2 ≤ q i := (r i).lo
  have hi (i : J) : q i ≤ limit (j i) := (r i).hi
  have hw := fun i => (j i).thin_ok _ (hi i)
  unfold code duo at inst
  have cq := inst.fst
  have level := inst.snd.fst
  have target := inst.snd.snd
  have cw := Case.localThin.weaken j input
  obtain ⟨x,y⟩ := read_pair input a len cq lo hi
  have leaf := Case.smallLeaf input target cq lo hi
  have eq := V.zmeq x target lo hw
  have prod := V.zmeq (V.zmmul x y cw cq lo hw) target lo hw
  have cf : V (fun i => (j i).budget) u (fun i => [factor (r i) (v i)]) := by
    refine (eq.branch (V.const input.src [true]) prod).congr fun i => ?_
    unfold factor
    dsimp only
    cases decide (first (j i) (q i) (v i) = (r i).X) <;> rfl
  have k := level.minus (n:=fun _ => 1) (V.const input.src (un 1))
  have ok := fun i => (Nat.sub_le (r i).k 1).trans (r i).ok
  have step := makeJoin cf (makeKey input cq k x lo hi ok) (makeKey input cq k y lo hi ok)
  have tipP := (V.const input.src [false]).append leaf
  refine ((level.natEq (n:=fun _ => 0) (V.const input.src (un 0))).branch tipP step).congr ?_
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
end FastLaw.TM.Slim
