import HWCapacity
import HWOccupied

namespace FastLaw.TM.Motion
open WG.Tape WG.Input WG.Multi WG.Valid

/-- One actual finite transition table on the raw input. L bounds both
the total number of visited or input cells and all head displacements.
The clock follows from determinism and this space bound. -/
structure Facts (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (L : ℕ) : Prop where
  guard : FiniteGuard p
  cells : Cells p hw z b L
  support : ∀ j n, Supported L (head (guarded p hw) (first p z) j n)
      ((run (guarded p hw) n (first p z)).tapes j)
  occupied : ∀ j n x, atPosition ((run (guarded p hw) n (first p z)).tapes j) x ≠ none →
      (j,head (guarded p hw) (first p z) j n + x) ∈ used p hw z
  halt : ∃ n ≤ 2^L, run (guarded p hw) n (first p z) = last p b ∧
      (run (guarded p hw) n (first p z)).pc.val = cap p ∧
      ∀ i < n, (run (guarded p hw) i (first p z)).pc.val ≠ cap p

variable {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {K : ℕ}

def stretch (p : Op) : ℕ := cap p + 1 + 12 * width p

theorem capacity_clock (p : Op) (s K : ℕ) :
    (cap p + 1)*3^(2*width p*(2*(s+2)^K+1)) ≤ 2^((s+2)^(K+stretch p)) := by
  let r := (s+2)^K
  have hr : 1 ≤ r := pow_pos (by omega : 0 < s+2) _
  have a : cap p+1 + 2*(2*width p*(2*r+1)) ≤ (s+2)^(K+stretch p) := by
    rw [pow_add]
    calc
      _ ≤ (cap p+1)*r + 2*(2*width p*(3*r)) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hr)
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = r * stretch p := by unfold stretch; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans
          (Nat.pow_le_pow_left (by omega) _))
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) a)
  rw [pow_add (2:ℕ) (cap p+1),pow_mul (2:ℕ) 2]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le
    (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) _)

theorem Safe.facts (h : Safe p hw z b ((z.length+2)^K)) :
    Facts p hw z b ((z.length+2)^(K+stretch p)) := by
  have le : (z.length+2)^(K+3*width p) ≤ (z.length+2)^(K+stretch p) :=
    Nat.pow_le_pow_right (by omega) (by unfold stretch; omega)
  obtain ⟨ys,f,l⟩ := h.total
  obtain ⟨n,lt,out,stop,early⟩ := h.first_halt
  exact ⟨guard_finite _,⟨ys.mono le,f,l.trans le⟩,(ys.mono le).support,occupied,
    n,lt.le.trans (capacity_clock p _ _),out,stop,early⟩

theorem uniform_facts {ι : Type} {x : ι → Bits} {y : ι → Bool} {P : ι → ℕ}
    (c : Small (fun i => (x i).length) P)
    (r : ∀ i, BRun (P i) p (init (digits (x i))) (init [y i])) :
    ∃ (q : Op) (e : 1 < width q) (k : ℕ), 0 < k ∧ FiniteGuard q ∧
      ∀ i, Facts q e (x i) (y i) (((x i).length+2)^k) := by
  obtain ⟨q,e,k,pk,fin,s⟩ := uniform c r
  exact ⟨q,e,k+stretch q,by omega,fin,fun i => (s i).facts⟩

#print Facts
#check uniform_facts
#print axioms capacity_clock
#print axioms Safe.facts
#print axioms uniform_facts
end FastLaw.TM.Motion
