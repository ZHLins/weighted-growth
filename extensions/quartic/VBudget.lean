import Lin
import SlimGame

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen

def GridRoom {ι : Type} (b d w : ι → ℕ) :=
  Lin b (fun i => d i*(2*(d i*(2*w i+4))+2))

variable {ι κ : Type} {b d w : ι → ℕ}

theorem GridRoom.sub (h : GridRoom b d w) (j : κ → ι) :
    GridRoom (fun i => b (j i)) (fun i => d (j i)) (fun i => w (j i)) :=
  Lin.sub h j

theorem GridRoom.fromGrid {g : (i : ι) → Fin (d i) → Fin (d i) → ℤ}
    (h : Sized b (fun i => gridCode (w i) (g i))) : GridRoom b d w :=
  Lin.mono h fun _ => (grid_length _ _).symm.le

theorem GridRoom.fromMod {q : ι → ℕ} {g : (i : ι) → Hom.Mat (ZMod (q i)) (d i)}
    (h : Sized b (fun i => zmcode (w i) (g i))) : GridRoom b d w :=
  Lin.mono h fun _ => (zmcode_length _ _).symm.le

theorem GridRoom.grid (h : GridRoom b d w) (g : (i : ι) → Fin (d i) → Fin (d i) → ℤ) :
    Sized b (fun i => gridCode (w i) (g i)) :=
  Lin.mono h fun _ => (grid_length _ _).le

theorem GridRoom.mod (h : GridRoom b d w) {q : ι → ℕ}
    (X : (i : ι) → Hom.Mat (ZMod (q i)) (d i)) :
    Sized b (fun i => zmcode (w i) (X i)) :=
  Lin.mono h fun _ => (zmcode_length _ _).le

theorem GridRoom.packet (h : GridRoom b d w) :
    Lin b (fun i => d i*d i*w i) := by
  refine Lin.mono h fun i => ?_
  nlinarith [Nat.zero_le (d i*d i*w i)]

theorem GridRoom.sq (h : GridRoom b d w) :
    Lin b (fun i => d i*d i) := by
  refine Lin.mono h fun i => ?_
  nlinarith [Nat.zero_le (d i*d i*w i)]

namespace Case

theorem budget_sq (i : Case) : (i.pay+1)^2 ≤ i.budget :=
  Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 2 ≤ 4)

theorem rawFits : Sized budget bits :=
  (Lin.self budget).mono fun i => (Nat.le_succ i.pay).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) (i.pay+1))

theorem grid_big : GridRoom budget Case.d roomBits := by
  refine (Lin.scale (Lin.self budget) 282).mono fun i => ?_
  have a := i.squared
  have b := i.linear
  have c : i.pay ≤ (i.pay+1)^2 := (Nat.le_succ i.pay).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have e := i.budget_sq
  have g : i.d*i.d*i.roomBits ≤ 68*i.budget := by
    refine (Nat.mul_le_mul (a.trans c) i.big_room).trans_eq ?_
    rw [budget_eq]; ring
  nlinarith only [a,b,c,e,g]

theorem grid_thin : GridRoom budget Case.d thin := by
  refine Lin.mono grid_big fun i => ?_
  have h : i.thin ≤ i.roomBits := by unfold thin roomBits; omega
  gcongr

theorem cubeFits : Lin budget (fun i => i.d*i.d*i.d) := by
  refine (Lin.self budget).mono fun i => ?_
  refine (Nat.mul_le_mul i.squared i.linear).trans ?_
  exact (show i.pay*i.pay ≤ (i.pay+1)^2 by rw [sq];gcongr <;> omega).trans i.budget_sq

theorem magFits : Lin budget (fun i => i.bits.length*(i.d*i.d+1)) := by
  refine (Lin.self budget).mono fun i => ?_
  refine le_trans ?_ i.budget_sq
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ i.squared)
end Case

namespace Slim

theorem key_length (a : Idx) : (key a).length ≤ 64*(game.size a+1) := by
  cases a with
  | inl i =>
    change (duo i.bits []).length ≤ 64*(count i+1)
    simp only [duo,List.length_append,digits_len,List.length_nil,count,Case.slots,Case.pay]
    omega
  | inr r =>
    change (duo r.data.bits (code r)).length ≤ 64*(count r.data+1)
    have h := r.ok
    have h1 := r.data.linear
    have h2 := r.data.squared
    have hw := Nat.le_mul_of_pos_left r.data.thin (Nat.mul_pos r.data.hd r.data.hd)
    simp only [code,duo,List.length_append,digits_len,un,List.length_replicate,
      fixed_length,zmcode_length,count,packet]
    change 2*r.data.bits.length + 1 + _ ≤ _
    have wh : r.data.thin ≤ 2*r.data.slots + r.data.d + 8 := le_rfl
    have e : r.data.slots = 24*r.data.d^3+r.data.bits.length+3 := rfl
    unfold Case.pay at h1 h2
    nlinarith only [e,wh,h1,h2,h,hw,Nat.zero_le r.data.d,
      Nat.zero_le r.data.bits.length,Nat.zero_le (r.data.d^3)]

theorem stack_size : Lin Case.budget
    (fun i => (6*i.d^3+2) * (64*(count i+1)+count i+1)) :=
  ((Lin.self Case.budget).scale 83000).mono Case.stack_bound

#print axioms key_length
#print axioms stack_size
#print axioms Case.grid_big
#print axioms Case.grid_thin
end Slim
end FastLaw.TM
