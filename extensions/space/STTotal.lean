import STSafe
import HWTime

namespace FastLaw.TM.ST
open WG.Multi
open WG.Single (pack col answer Control)
open WG.Valid (guarded first last cap stableGuard loadRaw)
open WG.Tape (Op Bits)

variable {N k : ℕ} {M : Table N k} {s : Tape N k}

theorem sustain {b : Bool} (h : s.1.1 = .done b) (n : ℕ) :
    (run M n s).1.1 = .done b := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [run]
    apply ih
    obtain ⟨⟨u,c⟩,l,r⟩ := s
    change u = .done b at h
    subst u
    rfl

theorem finish_at (M : Table N k) (c : Config N k) (n : ℕ) (hn : 0 < n)
    (e : c.pc.val = N) :
    (run M 1 (lift (pack c n))).1.1 = .done (answer (col c 0)) := by
  simp only [run,step,lift,pack,trans,WG.Single.delta,e,ite_true,WG.Single.head _ hn,
    Option.getD_some]

/-- Halt after at most one bounded round per source step and one
final inspection. This interval begins after loading the initial cell. -/
theorem duration (M : Table N k) (c : Config N k) (t n H : ℕ)
    (stable : ∀ d, d.pc.val = N → WG.Multi.next M d = d)
    (e : (WG.Multi.run M t c).pc.val = N)
    (hn : 0 < n) (hnH : n ≤ H) (r : WG.Single.Small c n)
    (s : ∀ j, WG.Single.Small (WG.Multi.run M j c) H) :
    ∃ i ≤ t*(2*H+3)+1, (run M i (lift (pack c n))).1.1 =
      .done (answer (col (WG.Multi.run M t c) 0)) := by
  induction t generalizing n c with
  | zero => exact ⟨1,by simp,finish_at M c n hn e⟩
  | succ t ih =>
    by_cases q : c.pc.val = N
    · have fix (j : ℕ) : WG.Multi.run M j c = c := by
        induction j with
        | zero => rfl
        | succ j h => rw [WG.Multi.run,stable c q,h]
      rw [fix]
      exact ⟨1,by omega,finish_at M c n hn q⟩
    have next (j : ℕ) : WG.Single.Small (WG.Multi.run M j (WG.Multi.next M c)) H :=
      s (j+1)
    obtain ⟨a,b,g⟩ := fit_bounds M c n H hn hnH r (next 0)
    obtain ⟨i,le,out⟩ := ih _ _ e (hn.trans_le a) b g next
    refine ⟨2*n+3+i,by rw [Nat.succ_mul t];omega,?_⟩
    rw [run_add,(cycle M c n q hn r).1,out,WG.Multi.run]

variable {p : Op} {hw : 1 < width p} {z : Bits} {b : Bool} {L : ℕ}

/-- Input cells and all head positions, including any time after halt. -/
def used (p : Op) (hw : 1 < width p) (z : Bits) : Set ℤ :=
  {i | (0 ≤ i ∧ i < (z.length : ℤ)) ∨
     ∃ j, head (guarded p hw) j (lift (loadRaw p z)) = i}

theorem Safe.cells (s : Safe p hw z b L) :
    (used p hw z).Finite ∧ (used p hw z).ncard ≤ 2*L+1 := by
  let I := Finset.Icc (-(L:ℤ)) L
  have sub : used p hw z ⊆ (↑I : Set ℤ) := by
    intro x hx
    change x ∈ I
    rw [Finset.mem_Icc]
    rcases hx with ⟨lo,hi⟩ | ⟨j,rfl⟩
    · have := s.1
      omega
    exact s.2.2 j
  refine ⟨I.finite_toSet.subset sub,(Set.ncard_le_ncard sub I.finite_toSet).trans ?_⟩
  rw [Set.ncard_coe_finset,Int.card_Icc]
  omega

theorem Safe.mono {K : ℕ} (s : Safe p hw z b L) (h : L ≤ K) : Safe p hw z b K := by
  refine ⟨s.1.trans h,s.2.1,fun j => ?_⟩
  have := s.2.2 j
  omega

/-- The right ray at startup contains exactly the raw binary input,
in order, with no end marker. The entire left ray is blank. -/
theorem raw_input (p : Op) (z : Bits) :
    (lift (loadRaw p z)).2.1 = WG.Single.blank ∧
    (∀ j, (lift (loadRaw p z)).2.2 j = z[j]?.map (WG.Single.letter (width p))) ∧
    (∀ j, (lift (loadRaw p z)).2.2 j ≠ none ↔ j < z.length) := by
  refine ⟨rfl,fun _ => rfl,fun j => ?_⟩
  change z[j]?.map (WG.Single.letter (width p)) ≠ none ↔ j < z.length
  simp

def result (p : Op) (hw : 1 < width p) (z : Bits) (n : ℕ) :=
  (run (guarded p hw) n (lift (loadRaw p z))).1.1

theorem clock (h : Motion.Safe p hw z b L) {t : ℕ}
    (e : WG.Multi.run (guarded p hw) t (first p z) = last p b) :
    ∃ i ≤ t*(4*L+5)+2, result p hw z i = .done b := by
  have endpc : (WG.Multi.run (guarded p hw) t (first p z)).pc.val = cap p := by
    rw [e]
    exact Nat.min_self _
  have sz := h.1
  obtain ⟨j,le,out⟩ := duration (guarded p hw) (first p z) t (max 1 z.length) (2*L+1)
    (stableGuard hw) endpc (by omega) (by omega) (WG.Single.small_input p z) h.small
  rw [e,show answer (col (last p b) 0) = b from WG.Single.answer_output p b] at out
  rw [show 2*(2*L+1)+3 = 4*L+5 by omega] at le
  exact ⟨1+j,by omega,by rw [result,run_add,(boot_step p hw z).1,out]⟩

theorem swell (t L : ℕ) (h : t ≤ 2^L) : t*(4*L+5)+2 < 2^(4*L+5) := by
  have a : 4*L+5 ≤ 2^(L+3) := by
    clear h
    induction L with
    | zero => decide
    | succ k ih => rw [show k+1+3=k+3+1 by omega,pow_succ];omega
  have u := Nat.mul_le_mul h a
  rw [← pow_add] at u
  have v : 4 ≤ 2^(L+(L+3)) := Nat.pow_le_pow_right (show 0 < (2:ℕ) from by decide) (show 2 ≤ L+(L+3) by omega)
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (show 0 < (2:ℕ) from by decide) (show L+(L+3)+1 ≤ 4*L+5 by omega))
  rw [pow_succ]; omega

structure Facts (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (L : ℕ) : Prop where
  finite : Hardware p
  safe : Safe p hw z b L
  cells : (used p hw z).Finite ∧ (used p hw z).ncard ≤ L
  halt : ∃ n < 2^L, result p hw z n = .done b ∧
      ∀ i < n, ∀ c, result p hw z i ≠ .done c

theorem total (m : Motion.Facts p hw z b L) : Facts p hw z b (4*L+5) := by
  classical
  have s := convert m.cells.1
  obtain ⟨f,c⟩ := s.cells
  refine ⟨hardware p,s.mono (by omega),⟨f,by omega⟩,?_⟩
  obtain ⟨t,lt,e,_,_⟩ := m.halt
  obtain ⟨j,le,y⟩ := clock m.cells.1 e
  have done : ∃ n, result p hw z n = .done b := ⟨j,y⟩
  let n := Nat.find done
  have endp : result p hw z n = .done b := Nat.find_spec done
  refine ⟨n,lt_of_le_of_lt (Nat.find_min' done y) (le.trans_lt (swell t L lt)),endp,?_⟩
  intro i hi d hd
  change (run (guarded p hw) i (lift (loadRaw p z))).1.1 = .done d at hd
  have after := sustain (M:=guarded p hw) hd (n-i)
  rw [←run_add,Nat.add_sub_of_le hi.le] at after
  change result p hw z n = .done d at after
  rw [endp] at after
  have eq := Control.done.inj after
  subst d
  exact Nat.find_min done hi hd

theorem Facts.mono {K : ℕ} (m : Facts p hw z b L) (h : L ≤ K) : Facts p hw z b K := by
  obtain ⟨n,lt,e,u⟩ := m.halt
  exact ⟨m.finite,m.safe.mono h,⟨m.cells.1,m.cells.2.trans h⟩,n,
    lt.trans_le (Nat.pow_le_pow_right (by decide) h),e,u⟩

#print axioms sustain
#print axioms duration
#print axioms Safe.cells
#print axioms raw_input
#print axioms clock
#print axioms swell
#print axioms total
#print axioms Facts.mono
end FastLaw.TM.ST
