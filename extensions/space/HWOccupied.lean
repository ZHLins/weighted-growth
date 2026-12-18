import HWCells

namespace FastLaw.TM.Motion
open WG.Tape WG.Input WG.Multi WG.Valid

/-- Every nonblank symbol originated on the input tape or was
written at a physically visited cell. -/
def Present (A : ℤ → Prop) (x : ℤ) (tr : Track) : Prop :=
  (∀ i : ℕ, tr.left i ≠ none → A (x-i-1)) ∧
    (∀ i : ℕ, tr.right i ≠ none → A (x+i))

variable {A : ℤ → Prop} {x : ℤ} {tr : Track}

theorem Present.move (s : Present A x tr) (r : A x) (d : Letter × Dir) :
    Present A (x + delta d.2) (WG.Multi.move tr d) := by
  rcases d with ⟨a,_|(_|_)⟩
  · rw [delta,add_zero]
    refine ⟨fun i h => s.1 i h, fun i h => ?_⟩
    cases i with
    | zero => simpa using r
    | succ i => exact s.2 (i+1) h
  · rw [delta]
    refine ⟨fun i h => ?_, fun i h => ?_⟩
    · convert s.1 (i+1) h using 1
      omega
    rcases i with _|(_|i)
    · convert s.1 0 h using 1
      omega
    · convert r using 1
      omega
    · convert s.2 (i+1) h using 1
      omega
  · rw [delta]
    refine ⟨fun i h => ?_, fun i h => ?_⟩
    · cases i with
      | zero => convert r using 1; omega
      | succ i => convert s.1 i h using 1; omega
    convert s.2 (i+1) h using 1
    omega

variable {p : Op} {hw : 1 < width p} {z : Bits}

theorem occupied (j : Fin (width p)) (n : ℕ) (x : ℤ)
    (h : atPosition ((run (guarded p hw) n (first p z)).tapes j) x ≠ none) :
    (j,head (guarded p hw) (first p z) j n + x) ∈ used p hw z := by
  let A := fun t : ℤ => (j,t) ∈ used p hw z
  let M := guarded p hw
  let u := first p z
  have present (m : ℕ) : Present A (head M u j m) ((run M m u).tapes j) := by
    induction m with
    | zero =>
      refine ⟨fun _ ne => False.elim (ne rfl), fun i ne => ?_⟩
      rw [head,zero_add]
      apply (mem_used j i).mpr
      left
      rwa [atPosition,ite_eq_right (by omega),Int.toNat_natCast]
    | succ m ih =>
      have e : A (head M u j m) := Or.inr ⟨m,rfl⟩
      rw [head_add,run_add,head,head,add_zero,run,run]
      exact ih.move e _
  unfold atPosition at h
  change A (head M u j n + x)
  split at h
  · convert (present n).1 (-x-1).toNat h using 1
    omega
  convert (present n).2 x.toNat h using 1
  omega

#print axioms Present.move
#print axioms occupied
end FastLaw.TM.Motion
