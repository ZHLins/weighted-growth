import HWPoly

namespace FastLaw.TM.Motion
open WG.Tape WG.Input WG.Multi WG.Valid

/-- Absolute physical support of a track in coordinates relative to its
initial head. The nearest left cell has offset -1, the scanned cell 0. -/
def Supported (L : ℕ) (x : ℤ) (tr : Track) : Prop :=
  (∀ i : ℕ, tr.left i ≠ none → -(L:ℤ) ≤ x-i-1 ∧ x-i-1 ≤ (L:ℤ)) ∧
    (∀ i : ℕ, tr.right i ≠ none → -(L:ℤ) ≤ x+i ∧ x+i ≤ (L:ℤ))

variable {N k L : ℕ} {x : ℤ} {tr : Track}

theorem Supported.move (s : Supported L x tr) (r : -(L:ℤ) ≤ x ∧ x ≤ (L:ℤ))
    (d : Letter × Dir) : Supported L (x + delta d.2) (WG.Multi.move tr d) := by
  rcases d with ⟨a,_|(_|_)⟩
  · refine ⟨fun i h => ?_, fun i h => ?_⟩
    · have := s.1 i h
      rw [delta,add_zero]
      exact this
    cases i with
    | zero => rw [delta,add_zero,Nat.cast_zero,add_zero]; exact r
    | succ i =>
      rw [delta,add_zero]
      exact s.2 (i+1) h
  · refine ⟨fun i h => ?_, fun i h => ?_⟩
    · have := s.1 (i+1) h
      rw [delta]
      omega
    rw [delta]
    rcases i with _|(_|i)
    · have := s.1 0 h
      omega
    · omega
    · have := s.2 (i+1) h
      omega
  · refine ⟨fun i h => ?_, fun i h => ?_⟩
    · rw [delta]
      cases i with
      | zero => omega
      | succ i => have := s.1 i h; omega
    have := s.2 (i+1) h
    rw [delta]
    omega

theorem Supported.deck {z : Bits} (s : z.length ≤ L) : Supported L 0 (deck z) := by
  refine ⟨fun i h => False.elim (h rfl), fun i h => ?_⟩
  by_cases e : z.length ≤ i
  · exact False.elim (h (List.getElem?_eq_none e))
  omega

theorem support_run (M : Table N k) (c : Config N k) (j : Fin k)
    (s : Supported L 0 (c.tapes j))
    (m : ∀ n, -(L:ℤ) ≤ head M c j n ∧ head M c j n ≤ (L:ℤ)) (n : ℕ) :
    Supported L (head M c j n) ((run M n c).tapes j) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [head_add,run_add]
    rw [head,head,add_zero,run,run]
    exact ih.move (m n) _

variable {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool}

theorem Safe.support (h : Safe p hw z b L) (j : Fin (width p)) (n : ℕ) :
    Supported L (head (guarded p hw) (first p z) j n)
      ((run (guarded p hw) n (first p z)).tapes j) :=
  support_run _ _ j (Supported.deck (Caps.init h.1 j.val)) (h.2.2 j) n

theorem Safe.small (h : Safe p hw z b L) (n : ℕ) :
    WG.Single.Small (run (guarded p hw) n (first p z)) (2*L+1) := by
  intro i le
  funext j
  have r := h.2.2 j n
  have s := h.support j n
  apply Prod.ext
  · by_contra ne
    have := s.1 i ne
    omega
  · by_contra ne
    have := s.2 i ne
    omega

#print axioms Supported.move
#print axioms support_run
#print axioms Safe.support
#print axioms Safe.small
end FastLaw.TM.Motion
