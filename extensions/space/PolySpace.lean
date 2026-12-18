import MultiSpace
import STTotal

namespace FastLaw.TM.ST
open WG.Multi
open WG.Valid (guarded loadRaw)
open WG.Tape (Op Bits)

variable {N k : ℕ} {M : Table N k} {s : Tape N k}

def Here (A : Set ℤ) (x : ℤ) (s : Tape N k) : Prop :=
  (∀ i : ℕ, s.2.1 i ≠ none → x-i-1 ∈ A) ∧
  (∀ i : ℕ, s.2.2 i ≠ none → x+i ∈ A)

theorem Here.step {A : Set ℤ} {x : ℤ} (a : Here A x s) (visit : x ∈ A) :
    Here A (x + moveBy M s) (ST.step M s) := by
  unfold moveBy ST.step
  generalize trans M s.1 (s.2.2 0) = z
  rcases z with ⟨_,_,_|(_|_)⟩
  · change Here A (x+0) _
    rw [add_zero]
    refine ⟨fun i h => a.1 i h,fun i h => ?_⟩
    cases i with
    | zero => simpa using visit
    | succ i => exact a.2 (i+1) h
  · change Here A (x+(-1)) _
    refine ⟨fun i h => ?_,fun i h => ?_⟩
    · convert a.1 (i+1) h using 1
      omega
    rcases i with _|(_|i)
    · convert a.1 0 h using 1
      omega
    · convert visit using 1
      omega
    · convert a.2 (i+1) h using 1
      omega
  · change Here A (x+1) _
    refine ⟨fun i h => ?_,fun i h => ?_⟩
    · cases i with
      | zero => convert visit using 1; omega
      | succ i => convert a.1 i h using 1; omega
    convert a.2 (i+1) h using 1
    omega

/-- A nonblank cell anywhere on either ray is already charged to
the input or to an actual visit by the same single head. -/
theorem occupied (p : Op) (hw : 1 < width p) (z : Bits) (n : ℕ) :
    Here (used p hw z) (head (guarded p hw) n (lift (loadRaw p z)))
      (run (guarded p hw) n (lift (loadRaw p z))) := by
  induction n with
  | zero =>
    rw [head,run]
    refine ⟨fun _ h => False.elim (h rfl),fun i h => ?_⟩
    have u := ((raw_input p z).2.2 i).mp h
    exact Or.inl ⟨by omega,by omega⟩
  | succ n ih =>
    rw [head_add,run_add,head,head,add_zero,run,run]
    exact ih.step (Or.inr ⟨n,rfl⟩)

theorem mem_used (p : Op) (hw : 1 < width p) (z : Bits) (n : ℕ) (x : ℤ) :
    let s := run (guarded p hw) n (lift (loadRaw p z))
    (if x < 0 then s.2.1 (-x-1).toNat else s.2.2 x.toNat) ≠ none →
      head (guarded p hw) n (lift (loadRaw p z)) + x ∈ used p hw z := by
  intro s h
  split at h
  · convert (occupied p hw z n).1 (-x-1).toNat h using 1
    omega
  convert (occupied p hw z n).2 x.toNat h using 1
  omega

#print axioms Here.step
#print axioms occupied
#print axioms mem_used
end FastLaw.TM.ST

namespace FastLaw.TM
open WG.Tape WG.Multi WG.Valid

theorem Motion.Facts.mono {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {L K : ℕ}
    (h : Motion.Facts p hw z b L) (e : L ≤ K) : Motion.Facts p hw z b K := by
  obtain ⟨n,t,r,a,u⟩ := h.halt
  exact ⟨h.guard,⟨h.cells.1.mono e,h.cells.2.1,h.cells.2.2.trans e⟩,
    (h.cells.1.mono e).support,h.occupied,n,
    t.trans (Nat.pow_le_pow_right (by decide) e),r,a,u⟩

def Accounted (p : Op) (hw : 1 < width p) (z : Bits) : Prop :=
  ∀ (n : ℕ) (x : ℤ),
    let s := ST.run (guarded p hw) n (ST.lift (loadRaw p z))
    (if x < 0 then s.2.1 (-x-1).toNat else s.2.2 x.toNat) ≠ none →
      ST.head (guarded p hw) n (ST.lift (loadRaw p z)) + x ∈ ST.used p hw z

def Both (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (K : ℕ) :=
  Motion.Facts p hw z b ((z.length+2)^K) ∧
  ST.Facts p hw z b ((z.length+2)^K) ∧ Accounted p hw z

theorem lift_space {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {K : ℕ}
    (m : Motion.Facts p hw z b ((z.length+2)^K)) : Both p hw z b (K+4) := by
  have one : 1 ≤ (z.length+2)^K := Nat.one_le_pow _ _ (by omega)
  have le : 4*(z.length+2)^K+5 ≤ (z.length+2)^(K+4) := by
    rw [pow_add]
    have lb := Nat.pow_le_pow_left (show 2 ≤ z.length+2 by omega) 4
    have t := Nat.mul_le_mul_left ((z.length+2)^K) lb
    omega
  exact ⟨m.mono (by omega),(ST.total m).mono le,ST.mem_used p hw z⟩

/-- A common exponent and a fixed choice of hardware precede all input
strings. Both machines count actual tape visits and initial data. -/
theorem poly_space :
    ∃ (p : Op) (hw : 1 < width p) (K : ℕ), 0 < K ∧ FiniteGuard p ∧ ST.Hardware p ∧
    ∀ z : Bits, ∃ b : Bool, Both p hw z b K ∧ (b = true ↔ Accepts z) := by
  obtain ⟨p,hw,k,_,f,r⟩ := multi_space
  refine ⟨p,hw,k+4,by omega,f,ST.hardware p,fun z => ?_⟩
  obtain ⟨b,h,a⟩ := r z
  exact ⟨b,lift_space h,a⟩

theorem accepts_case (i : Case) : Accepts i.bits ↔ Hom.answer i.A = true := by
  constructor
  · rintro ⟨d,hd,a,ha,A,e,h⟩
    let j : Case := ⟨d,a,hd,ha,A⟩
    obtain ⟨_,_,_,run⟩ := Search.canonical
    obtain ⟨_,u⟩ := (run i).runs
    obtain ⟨_,v⟩ := (run j).runs
    change i.bits = j.bits at e
    rw [e] at u
    have eq : (!Hom.answer i.A) = (!Hom.answer j.A) := uniqueTop u v
    have t := eq.trans (congrArg Bool.not ((Task.journal j).mpr h))
    cases e : Hom.answer i.A <;> simp [e] at t ⊢
  exact fun h => ⟨i.d,i.hd,i.a,i.ha,i.A,rfl,(Task.journal i).mp h⟩

/-- The two specializations use the same machines on canonical and
malformed input. The canonical conclusion uses the journal predicate. -/
theorem rational_space :
    ∃ (p : Op) (hw : 1 < width p) (K : ℕ), 0 < K ∧ FiniteGuard p ∧ ST.Hardware p ∧
    (∀ z : Bits, ¬Legal z → Both p hw z false K) ∧
    (∀ d a : ℕ, ∀ A : Fin a → Hom.Mat ℚ d, 0 < d → 0 < a →
      Both p hw (WG.EndToEnd.inputBits d (WG.MachineC.input A)) (Hom.answer A) K ∧
      (Hom.answer A = true ↔ WG.Journal.Subexp A) ∧
      (Hom.answer A = false ↔ WG.Public.Free A)) := by
  obtain ⟨p,hw,K,k,f,g,r⟩ := poly_space
  refine ⟨p,hw,K,k,f,g,?_,?_⟩
  · intro z bad
    obtain ⟨b,h,e⟩ := r z
    have v : b = false := Bool.eq_false_iff.mpr fun t => by
      obtain ⟨d,hd,a,ha,A,hz,_⟩ := e.mp t
      exact bad ⟨d,hd,a,ha,A,hz⟩
    exact v ▸ h
  intro d a A hd ha
  let i := Case.mk d a hd ha A
  obtain ⟨b,h,e⟩ := r i.bits
  have v : b = Hom.answer i.A := Bool.eq_iff_iff.mpr (e.trans (accepts_case i))
  rw [v] at h
  exact ⟨h,Task.journal i,(Hom.homogeneous _ hd ha).2.1⟩

#print ST.Hardware
#print ST.used
#print ST.step
#print ST.trans
#print ST.Safe
#print ST.Within
#print ST.Facts
#print Accounted
#print Both
#check poly_space
#check rational_space
#print axioms Motion.Facts.mono
#print axioms lift_space
#print axioms accepts_case
#print axioms poly_space
#print axioms rational_space
end FastLaw.TM
