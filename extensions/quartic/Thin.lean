import PolySpace

namespace FastLaw.TM

def fourth (z : WG.Tape.Bits) := (z.length+1)^4

namespace Case
def budget (i : Case) := fourth i.bits
def thin (i : Case) := 2*i.slots + i.d + 8

theorem thin_ok (i : Case) (q : ℕ) (h : q ≤ Residue.limit i) :
    q.size + q.size + i.d.size + 4 ≤ i.thin := by
  have a : q.size ≤ i.slots := Residue.modulus_size i h
  have b : i.d.size ≤ i.d := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold thin
  omega

theorem squared (i : Case) : i.d*i.d ≤ i.pay := i.square
theorem linear (i : Case) : i.d ≤ i.pay :=
  (Nat.le_mul_of_pos_right _ i.hd).trans i.squared

/-- Keep the dimension explicit until after multiplying frame size by depth. -/
theorem frame_bounds (i : Case) :
    i.slots ≤ 28*(i.d*(i.pay+1)) ∧
    i.thin ≤ 65*(i.d*(i.pay+1)) ∧
    6*i.d^3+2 ≤ 8*(i.d*(i.pay+1)) := by
  have d := i.hd
  have a := Nat.le_mul_of_pos_left (i.pay+1) d
  have b : i.d ≤ i.d*(i.pay+1) := Nat.le_mul_of_pos_right i.d (Nat.succ_pos i.pay)
  have c : i.d^3 ≤ i.d*(i.pay+1) := by
    rw [pow_succ',sq]
    exact Nat.mul_le_mul_left _ (i.squared.trans (Nat.le_succ _))
  unfold thin slots
  omega

theorem big_room (i : Case) : i.roomBits ≤ 68*(i.pay+1)^2 := by
  have l : i.thin ≤ 65*(i.pay+1)^2 := by
    rw [sq]
    exact i.frame_bounds.2.1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := i.linear; omega)))
  have m : i.magnitude ≤ (i.pay+1)^2+1 := by
    change i.pay*(i.d*i.d+1)+1 ≤ _
    rw [sq]
    exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ i.squared))
  unfold thin at l
  unfold roomBits
  have : 1 ≤ (i.pay+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  omega

theorem budget_eq (i : Case) : i.budget = (i.pay+1)^4 := rfl

theorem stack_bound (i : Case) :
    (6*i.d^3+2) * (64*((i.slots + (i.d*i.d*i.thin + i.d*i.d*i.thin))+1) +
       (i.slots + (i.d*i.d*i.thin + i.d*i.d*i.thin)) + 1) ≤ 83000*i.budget := by
  let a := i.pay+1
  let u := i.d*a
  obtain ⟨slots,w,k⟩ := i.frame_bounds
  have l : u ≤ a*u := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have b : 1 ≤ u := Nat.mul_pos i.hd (Nat.succ_pos _)
  have p : i.d*i.d*i.thin ≤ 65*(a*u) := by
    have h := Nat.mul_le_mul (i.squared.trans (Nat.le_succ _)) w
    exact h.trans_eq (by unfold u a; rw [Nat.succ_eq_add_one]; ring)
  change i.slots ≤ 28*u at slots
  have t : a*u*u ≤ a^4 := by
    calc
      _ = (i.d*i.d)*a^3 := by unfold u; ring
      _ ≤ a*a^3 := Nat.mul_le_mul_right _ (i.squared.trans (Nat.le_succ _))
      _ = _ := by ring
  rw [budget_eq]
  refine (Nat.mul_le_mul k (show _ ≤ 10335*(a*u) by omega)).trans ?_
  change 8*u*(10335*(a*u)) ≤ 83000*a^4
  nlinarith only [t, Nat.zero_le (a^4)]

#print axioms thin_ok
#print axioms frame_bounds
#print axioms big_room
#print axioms stack_bound
end Case
end FastLaw.TM
