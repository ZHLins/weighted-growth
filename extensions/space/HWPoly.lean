import HWGuard
import TotalTape

namespace FastLaw.TM.Motion
open WG.Tape WG.Input WG.Multi

variable {ι : Type} {x : ι → Bits} {y : ι → Bool} {p : Op} {L : ι → ℕ}

/-- A single raw-input machine, with no dependence of its hardware on
the inputs. This does not use the elapsed time of the stack program. -/
theorem uniform (c : Small (fun i => (x i).length) L)
    (r : ∀ i, BRun (L i) p (init (digits (x i))) (init [y i])) :
    ∃ (q : Op) (hw : 1 < width q) (k : ℕ), 0 < k ∧ FiniteGuard q ∧
      ∀ i, Safe q hw (x i) (y i) (((x i).length+2)^k) := by
  let s := fun i => (x i).length
  obtain ⟨k,h⟩ := (((Small.num s 12).mul (Small.self s)).add (Small.num s 4)).add c
  refine ⟨.seq (.pop 1) p,Nat.le_max_left 2 _,k+1,Nat.succ_pos _,guard_finite _,fun i => ?_⟩
  exact (r i).hardware.mono ((h i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)))

/-- The guarded prefix also preserves the degree of any positive-degree
polynomial bound. -/
theorem degree {C k : ℕ} (pos : 0 < k)
    (c : ∀ i, L i ≤ C*((x i).length+1)^k)
    (r : ∀ i, BRun (L i) p (init (digits (x i))) (init [y i])) :
    ∃ (q : Op) (hw : 1 < width q), FiniteGuard q ∧
      ∀ i, Safe q hw (x i) (y i) ((12+C)*((x i).length+1)^k) := by
  refine ⟨.seq (.pop 1) p,Nat.le_max_left 2 _,guard_finite _,fun i => (r i).hardware.mono ?_⟩
  have d : (x i).length+1 ≤ ((x i).length+1)^k :=
    Nat.le_self_pow pos.ne' _
  rw [add_mul]
  specialize c i
  omega

#print axioms uniform
#print axioms degree
end FastLaw.TM.Motion
