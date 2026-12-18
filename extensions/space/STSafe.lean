import STCycle
import HWBlank

namespace FastLaw.TM.ST
open WG.Multi
open WG.Single (pack col answer Control)
open WG.Valid (guarded first last cap stableGuard loadRaw loadRawStep)
open WG.Tape (Op Bits)

variable {N k h : ℕ} {b : Bool} {M : Table N k} {s t : Tape N k}

/-- The head coordinate is relative to the input origin. The bound
is required for every physical step, also beyond the first halt. -/
def Within (M : Table N k) (s : Tape N k) (b : Bool) (h : ℕ) :=
  (∃ n, (run M n s).1.1 = .done b) ∧
  ∀ n, -(h:ℤ) ≤ head M n s ∧ head M n s ≤ (h:ℤ)

/-- For a round returning to the same origin, the distance to either
endpoint bounds the absolute head coordinate at any intermediate step. -/
theorem Path.before {n : ℕ} (p : Path M n s t 0) (cost : n ≤ 2*h+1)
    (v : Within M t b h) : Within M s b h := by
  obtain ⟨⟨j,hj⟩,safe⟩ := v
  refine ⟨⟨n+j,by rw [run_add,p.1,hj]⟩,fun i => ?_⟩
  by_cases le : i ≤ n
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le le
    have r := head_time M i s
    have u := head_time M a (run M i s)
    have e := p.2
    rw [head_add] at e
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
  rw [head_add,p.1,p.2,zero_add]
  exact safe a

theorem stopped (s : Tape N k) (e : s.1 = (.done b,none)) : Within M s b h := by
  have idle : step M s = s := by
    obtain ⟨⟨q,u⟩,l,r⟩ := s
    change (q,u) = (.done b,none) at e
    cases e
    simp only [step,trans,WG.Single.delta,WG.Single.restoreRay]
  refine ⟨⟨0,congrArg Prod.fst e⟩,fun i => ?_⟩
  have zero : moveBy M s = 0 := by
    simp only [moveBy,e,trans,WG.Single.delta]
    rfl
  induction i with
  | zero => rw [head]; omega
  | succ i ih => rwa [head,idle,zero,zero_add]

theorem halt (M : Table N k) (c : Config N k) (n : ℕ) (hn : 0 < n)
    (e : c.pc.val = N) : Within M (lift (pack c n)) (answer (col c 0)) h := by
  have r : Path M 1 (lift (pack c n)) (step M (lift (pack c n))) 0 := by
    refine Path.single rfl ?_
    simp only [moveBy,lift,pack,trans,WG.Single.delta,e,ite_true]
    rfl
  apply r.before (by omega)
  apply stopped
  simp only [step,lift,pack,trans,WG.Single.delta,e,ite_true,WG.Single.head _ hn,
    Option.getD_some]

theorem iterate (M : Table N k) (c : Config N k) (t n H : ℕ)
    (stable : ∀ d, d.pc.val = N → WG.Multi.next M d = d)
    (e : (WG.Multi.run M t c).pc.val = N)
    (hn : 0 < n) (hnH : n ≤ H) (r : WG.Single.Small c n)
    (s : ∀ j, WG.Single.Small (WG.Multi.run M j c) H) :
    Within M (lift (pack c n)) (answer (col (WG.Multi.run M t c) 0)) (H+1) := by
  induction t generalizing n c with
  | zero => exact halt M c n hn e
  | succ t ih =>
    by_cases q : c.pc.val = N
    · have fix (j : ℕ) : WG.Multi.run M j c = c := by
        induction j with
        | zero => rfl
        | succ j h => rw [WG.Multi.run,stable c q,h]
      rw [fix]
      exact halt M c n hn q
    have next (j : ℕ) : WG.Single.Small (WG.Multi.run M j (WG.Multi.next M c)) H :=
      s (j+1)
    obtain ⟨a,b,g⟩ := fit_bounds M c n H hn hnH r (next 0)
    exact (cycle M c n q hn r).before (by omega)
      (ih _ _ e (hn.trans_le a) b g next)

/-- Raw input, an injective two-symbol encoding and a blank elsewhere.
All hardware depends only on p and its finite guarded transition table. -/
def Safe (p : Op) (hw : 1 < width p) (z : Bits) (b : Bool) (L : ℕ) : Prop :=
  z.length ≤ L ∧ Within (guarded p hw) (lift (loadRaw p z)) b L

def Hardware (p : Op) : Prop :=
  Finite (Ctrl (cap p) (width p)) ∧
  Finite (Option (WG.Single.Cell (width p))) ∧
  Function.Injective (WG.Single.letter (width p))

theorem hardware (p : Op) : Hardware p :=
  ⟨finite_ctrl _ _,WG.Single.finiteAlphabet _,WG.Single.letter_injective p⟩

variable {p : Op} {hw : 1 < width p} {z : Bits} {L : ℕ}

theorem boot_step (p : Op) (hw : 1 < width p) (z : Bits) :
    Path (guarded p hw) 1 (lift (loadRaw p z))
      (lift (pack (first p z) (max 1 z.length))) 0 := by
  apply Path.single
  · exact congrArg lift (loadRawStep hw z)
  rfl

theorem convert (s : Motion.Safe p hw z b L) : Safe p hw z b (2*L+2) := by
  obtain ⟨t,e⟩ := s.2.1
  have sz := s.1
  have endpc : (WG.Multi.run (guarded p hw) t (first p z)).pc.val = cap p := by
    rw [e]
    exact Nat.min_self _
  have r := iterate (guarded p hw) (first p z) t (max 1 z.length) (2*L+1)
    (stableGuard hw) endpc (by omega) (by omega) (WG.Single.small_input p z) s.small
  rw [e] at r
  have o : answer (col (last p b) 0) = b := WG.Single.answer_output p b
  rw [o] at r
  exact ⟨by omega,(boot_step p hw z).before (by omega) r⟩

#print axioms Path.before
#print axioms stopped
#print axioms halt
#print axioms iterate
#print axioms hardware
#print axioms boot_step
#print axioms convert
end FastLaw.TM.ST
