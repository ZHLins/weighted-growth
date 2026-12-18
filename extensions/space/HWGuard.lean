import HWCompile

namespace FastLaw.TM
open WG.Tape WG.Input WG.Multi WG.Valid

namespace Motion

variable {L K : ℕ} {p : Op} {z : Bits} {b : Bool}

/-- The bound covers the raw input and both directions from the initial
head on each tape, from time zero through halting and every later step. -/
def Safe (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (L : ℕ) : Prop :=
  z.length ≤ L ∧
  (∃ n, run (guarded p hw) n (first p z) = last p b) ∧
  ∀ j n, -(L:ℤ) ≤ head (guarded p hw) (first p z) j n ∧
    head (guarded p hw) (first p z) j n ≤ (L:ℤ)

theorem Safe.mono {hw : 1 < width p} (s : Safe p hw z b L) (le : L ≤ K) :
    Safe p hw z b K := by
  refine ⟨s.1.trans le,s.2.1,fun j n => ?_⟩
  obtain ⟨a,c⟩ := s.2.2 j n
  omega

theorem graft_head (hw : 1 < width p) (c : Config (size p) (width p))
    (j : Fin (width p)) (n : ℕ) :
    head (guarded p hw) (relabel c) j n = head (machine p) c j n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [head,head,graft_next,ih]
    have e : ∀ f, guarded p hw (up c.pc) f =
        (up (machine p c.pc f).1,(machine p c.pc f).2) := by
      intro f
      simp only [guarded,up,Nat.le_add_right,dite_true,Nat.add_sub_cancel_left]
    simp only [shift,relabel,e]

theorem halt_head (p : Op) (s : Store) (j : Fin (width p)) (n : ℕ) :
    head (machine p) (stopped p s) j n = 0 := by
  have idle : shift (machine p) (stopped p s) j = 0 := by
    have eq : compile p (size p) = .go (size p) := by simp [compile]
    rw [machine,stopped,snap,shift_of _ le_rfl eq]
    rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : WG.Multi.next (machine p) (stopped p s) = stopped p s := halt_next p _
    rw [head,e,idle,ih,add_zero]

theorem track {s t : Store} (h : BRun L p s t) (j : Fin (width p)) (n : ℕ) :
    -(L:ℤ) ≤ head (machine p) (boot p s) j n ∧ head (machine p) (boot p s) j n ≤ (L:ℤ) := by
  obtain ⟨m,e,g,r⟩ := compiled_machine h
  have a := at_deck h.src j
  have b : Inside L (location s j + head (machine p) (boot p s) j n) := by
    by_cases le : n ≤ m
    · exact r j n le
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
    rw [head_add,e,halt_head,add_zero,g]
    exact at_deck h.dst j
  unfold Inside at *
  omega

theorem guard_track (hw : 1 < width p) (h : BRun L p (init (digits z)) (init [b])) :
    Safe p hw z b (12*z.length+4+L) := by
  obtain ⟨n,r⟩ := h.runs
  refine ⟨by omega,⟨_,framed hw r⟩,fun j t => ?_⟩
  by_cases le : t ≤ 12*z.length+4
  · have := head_time (guarded p hw) (first p z) j t
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
  rw [head_add,framing,graft_head]
  have c := head_time (guarded p hw) (first p z) j (12*z.length+4)
  have d := track h j l
  omega

end Motion

theorem BRun.hardware {p : Op} {z : Bits} {b : Bool} {L : ℕ}
    (h : BRun L p (init (digits z)) (init [b])) :
    Motion.Safe (.seq (.pop 1) p) (Nat.le_max_left 2 (width p)) z b (12*z.length+4+L) := by
  have neutral : BRun L (.pop 1) (init (digits z)) (init (digits z)) := by
    have a := BRun.pop (i:=1) h.src
    have e : WG.Tape.put (init (digits z)) 1 ((init (digits z) 1).tail) = init (digits z) := by
      funext i
      by_cases hi : i = 1
      · subst i; rfl
      simp [WG.Tape.put,hi]
    rwa [e] at a
  exact Motion.guard_track _ (neutral.seq h)

#print Motion.Safe
#print axioms Motion.graft_head
#print axioms Motion.halt_head
#print axioms Motion.track
#print axioms Motion.guard_track
#print axioms BRun.hardware
end FastLaw.TM
