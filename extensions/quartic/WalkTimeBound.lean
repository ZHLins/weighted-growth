import WalkTimeHW
import CounterWitness

namespace FastLaw.TM.Slim
open WG.Tape WG.Input WG.Multi
open WG.Valid (guarded cap valid valid_iff)
open Search (Trail Delay)
variable {c s p : Op} {n : ℕ}

/-- Neither physical device can have halted at any time through T. -/
def Lower (q : Op) (hw : 1 < width q) (z : Bits) (T : ℕ) :=
  (∀ t, (run (guarded q hw) t (WG.Valid.first q z)).pc.val = cap q → T < t) ∧
  (∀ t b, ST.result q hw z t = .done b → T < t)

theorem Lower.weaken {q : Op} {hw : 1 < width q} {z : Bits} {m : ℕ}
    (h : Lower q hw z n) (le : m ≤ n) : Lower q hw z m :=
  ⟨fun t e => le.trans_lt (h.1 t e),fun t b e => le.trans_lt (h.2 t b e)⟩

theorem Devices.from_trace (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) {z : Bits}
    (h : Trail p (Search.call (game.root (.inl i)) ++ [false]) z n) :
    Lower (device c s p) hw i.bits n := by
  obtain ⟨j,hc⟩ := dev.1 i.bits
  rw [show valid i.bits = true from (valid_iff _).mpr i.legal] at hc
  obtain ⟨_,hs⟩ := dev.2.1 i
  have test : Delay (Search.Game.setupOp s p) (init (digits i.bits)) n :=
    h.solve_delay.after hs
  have cut : Runs (.pop 0) (init (true :: digits i.bits)) (init (digits i.bits)) 1 :=
    WG.Valid.rawPass (WG.Gen.cut true _)
  have good := (test.first Dispatch.negate).after cut
  have routed : Delay (Dispatch.route c (Search.Game.setupOp s p)) (init (digits i.bits)) n :=
    (good.yes (i:=0) rfl Dispatch.reject).after hc
  have neutral : Runs (.pop 1) (init (digits i.bits)) (init (digits i.bits)) 1 := by
    have a := Runs.pop (init (digits i.bits)) 1
    have e : put (init (digits i.bits)) 1 ((init (digits i.bits) 1).tail) = init (digits i.bits) := by
      funext j
      by_cases hj : j = 1
      · subst j; rfl
      simp [put,hj]
    rwa [e] at a
  have d : Delay (device c s p) (init (digits i.bits)) n := routed.after neutral
  exact ⟨fun _ e => d.multi hw e,fun _ _ e => d.single hw e⟩

/-- Every yes-instance of the growth language yields a negative
existential test. This forces a complete pass through the root counter. -/
theorem Devices.lower (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) (yes : Hom.answer i.A = true) :
    Lower (device c s p) hw i.bits (2*(2^count i)+1) := by
  obtain ⟨W,P,h⟩ := dev.2.2 i
  have neg : game.answer (.inl i) = false := by change (!Hom.answer i.A) = false;rw [yes];rfl
  exact dev.from_trace hw i (game.failed_search correct (.inl i) neg h [false])

theorem Devices.input_lower (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) (yes : Hom.answer i.A = true) :
    Lower (device c s p) hw i.bits (2^i.bits.length) := by
  have h : i.bits.length ≤ count i := by unfold count Case.slots Case.pay; omega
  exact (dev.lower hw i yes).weaken
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans (by omega))

theorem packet_lower (i : Case) : 48*i.d^5 ≤ packet i := by
  calc
    _ = i.d*i.d*(48*i.d^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by unfold Case.thin Case.slots;omega)

theorem Devices.dimension_lower (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) (yes : Hom.answer i.A = true) :
    Lower (device c s p) hw i.bits (2^(96*i.d^5)) := by
  have h : 96*i.d^5 ≤ count i := by unfold count; have := packet_lower i;omega
  exact (dev.lower hw i yes).weaken
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans (by omega))

/-- Arbitrary polynomial clocks fail on all sufficiently large members
of the one-generator zero family. This conclusion concerns these devices. -/
theorem Devices.no_poly (dev : Devices c s p) (hw : 1 < width (device c s p))
    (C K d : ℕ) (hd : 0 < d) (large : max C.size K ≤ d) :
    let z := (zeroCase d hd).bits
    Lower (device c s p) hw z (C*(z.length+1)^K) := by
  apply (dev.dimension_lower hw _ (zero_answer d hd)).weaken
  have s := zero_size d hd
  have a : (zeroCase d hd).bits.length+1 ≤ 2^(7*d) := by
    calc
      _ ≤ 2^5 * d^2 := by have := pow_pos hd 2;omega
      _ ≤ 2^5 * (2^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have b : C ≤ 2^d := (Nat.lt_size_self C).le.trans
    (Nat.pow_le_pow_right (by decide) ((le_max_left ..).trans large))
  refine (Nat.mul_le_mul b (Nat.pow_le_pow_left a K)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change d + 7*d*K ≤ 96*d^5
  have hk : K ≤ d := (le_max_right ..).trans large
  have le := Nat.pow_le_pow_right hd (by decide : 2 ≤ 5)
  have lin := Nat.le_self_pow (by decide : 2 ≠ 0) d
  nlinarith only [Nat.mul_le_mul_left d hk,le,lin,Nat.zero_le d]

#print Lower
#print axioms Devices.from_trace
#print axioms Devices.lower
#print axioms Devices.input_lower
#print axioms Devices.dimension_lower
#print axioms Devices.no_poly
end FastLaw.TM.Slim
