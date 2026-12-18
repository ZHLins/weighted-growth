import WalkTimeBound
import WalkTimeSum
import RootWitness

namespace FastLaw.TM.Slim
open WG.Tape WG.Input WG.Multi
open WG.Bin (val)
open FastLaw.Residue
open Search (Trail Delay fork)
variable {c s p : Op}

/-- For any requested target, keep the first matrix fixed and vary the
entire second packet. The redundant disjunct A = X makes the factor test
succeed for every choice, including different codes of the same matrix. -/
theorem factor_family (r : Goal) :
    ∃ f : Fin (2^packet r.data) → Bits, Function.Injective f ∧
       (∀ j, (f j).length = count r.data) ∧ (∀ j, factor r (f j) = true) := by
  obtain ⟨a,ha,hx⟩ := draw_onto r.data.d r.q r.data.thin r.lo (r.data.thin_ok _ r.hi) r.X
  change a.length = packet r.data at ha
  let slots := List.replicate r.data.slots false
  have hs : slots.length = r.data.slots := List.length_replicate ..
  let f := fun j : Fin (2^packet r.data) => slots ++ (a ++ fixed (packet r.data) j.val)
  refine ⟨f,?_,fun j => ?_,fun j => ?_⟩
  · intro j k e
    simp only [f,List.append_cancel_left_eq] at e
    have eq := congrArg val e
    rw [fixed_exact j.isLt,fixed_exact k.isLt] at eq
    exact Fin.ext eq
  · simp only [f,List.length_append,hs,ha,fixed_length,count]
  have lower : first r.data r.q (f j) = r.X := by
    unfold first f
    have front (u : Bits) : (a ++ u).take (packet r.data) = a := by rw [← ha,List.take_left]
    rw [← hs,List.drop_left,front,hx]
  simp [factor,lower]

/-- The same failed recursive search must occur for each member of
the family. Each failed conjunction really visits a failed child. -/
theorem Devices.request (dev : Devices c s p) (r : Goal)
    (neg : game.answer (.inr r) = false) :
    game.Reject p (.inr r) (2^(packet r.data*r.k)) := by
  suffices ∀ n, ∀ r : Goal, r.k = n → game.answer (.inr r) = false →
      game.Reject p (.inr r) (2^(packet r.data*n)) from this r.k r rfl neg
  intro n
  induction n with
  | zero =>
    intro r _ bad u
    obtain ⟨W,P,h⟩ := dev.2.2 r.data
    exact (game.failed_search correct (.inr r) bad h u).less (by simp)
  | succ n ih =>
    intro r hk bad
    obtain ⟨W,P,h⟩ := dev.2.2 r.data
    obtain ⟨f,inj,len,factorOk⟩ := factor_family r
    rw [Nat.mul_succ,add_comm,pow_add]
    refine game.charge_many correct bad h f inj len (fun j => ?_)
    let X := first r.data r.q (f j)
    let Y := second r.data r.q (f j)
    have pos : r.k ≠ 0 := by omega
    refine game.charge_and correct bad h (len j) (child r X) (child r Y) rfl rfl ?_ ?_ ?_ ?_
    · change finishNode (.inr r) (f j) = _
      rw [finishNode,ite_eq_right pos,join,ite_eq_left (factorOk j)]
      rfl
    · change check (.inr r) (f j) = _
      rw [check,ite_eq_right pos,factorOk,Bool.true_and]
      rfl
    · exact ih _ (show r.k-1 = n by omega)
    · exact ih _ (show r.k-1 = n by omega)

theorem root_failure (i : Case) (hd : 2 ≤ i.d) :
    ∃ v : Bits, v.length = count i ∧ test i v = true := by
  obtain ⟨q,lo,hi,X,Y,_,ne⟩ := witness i hd
  obtain ⟨v,len,eq,hx,hy⟩ := triplet i q lo hi X Y
  refine ⟨v,len,?_⟩
  subst q
  rw [test,hx,hy]
  exact decide_eq_true ne

/-- A root disagreement can be chosen independently of reachability.
On a yes-instance its conjunction must fail, so some depth-6d³ test
actually fails after being executed. -/
theorem Devices.nested (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) (hd : 2 ≤ i.d) (yes : Hom.answer i.A = true) :
    Lower (device c s p) hw i.bits (2^(packet i*(6*i.d^3))) := by
  obtain ⟨v,len,fail⟩ := root_failure i hd
  obtain ⟨W,P,h⟩ := dev.2.2 i
  have neg : game.answer (.inl i) = false := by change (!Hom.answer i.A) = false;rw [yes];rfl
  let X := first i (chosen i v) v
  let Y := second i (chosen i v) v
  have hit : game.RejectCheck p (.inl i) v (2^(packet i*(6*i.d^3))) := by
    refine game.charge_and correct neg h len (startChild i v X) (startChild i v Y)
      rfl rfl ?_ ?_ ?_ ?_
    · change finishNode (.inl i) v = _
      rw [finishNode,join,ite_eq_left fail]
      rfl
    · change check (.inl i) v = _
      rw [check,fail,Bool.true_and]
      rfl
    · exact dev.request _
    · exact dev.request _
  have slow := game.charge_many correct neg h (fun _ : Fin 1 => v)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => len) (fun _ => hit)
  rw [one_mul] at slow
  exact dev.from_trace hw i (slow [false])

theorem Devices.eighth (dev : Devices c s p) (hw : 1 < width (device c s p))
    (i : Case) (hd : 2 ≤ i.d) (yes : Hom.answer i.A = true) :
    Lower (device c s p) hw i.bits (2^(288*i.d^8)) := by
  apply (dev.nested hw i hd yes).weaken
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by ring_nf; exact le_rfl : 288*i.d^8 ≤ 48*i.d^5*(6*i.d^3))
    (Nat.mul_le_mul_right _ (packet_lower i))

/-- Matching order in the exponent along an unbounded input family.
This does not constrain a different decision procedure. -/
theorem Devices.fourth_lower (dev : Devices c s p) (hw : 1 < width (device c s p))
    (d : ℕ) (hd : 2 ≤ d) :
    let z := (zeroCase d (by omega)).bits
    Lower (device c s p) hw z (2^(fourth z/676)) := by
  let pos : 0 < d := by omega
  refine (dev.eighth hw (zeroCase d pos) hd (zero_answer d pos)).weaken ?_
  apply Nat.pow_le_pow_right (by decide)
  have len : (zeroCase d pos).bits.length + 1 ≤ 21*d^2 := by
    have := zero_size d pos
    have := pow_pos pos 2
    omega
  have bound : fourth (zeroCase d pos).bits ≤ 194481*d^8 :=
    (Nat.pow_le_pow_left len 4).trans_eq (by ring)
  change fourth (zeroCase d pos).bits / 676 ≤ 288*d^8
  omega

#print axioms factor_family
#print axioms Devices.request
#print axioms root_failure
#print axioms Devices.nested
#print axioms Devices.eighth
#print axioms Devices.fourth_lower
end FastLaw.TM.Slim
