import HWPoly

namespace FastLaw.TM.ST
open WG.Multi
open WG.Single (Control Cell Act Ray State front rest blank emptyCell slide
  pack sweepState written rray lray col act posted prior)

abbrev Ctrl (N k : ℕ) := Control N k × Option (Cell k)
abbrev Tape (N k : ℕ) := Ctrl N k × Ray k × Ray k

variable {N k : ℕ}

theorem finite_ctrl (N k : ℕ) : Finite (Ctrl N k) := by
  let := WG.Single.finiteControl N k
  let := WG.Single.finiteAlphabet k
  infer_instance

def lift (s : State N k) : Tape N k := ((s.q,none),s.l,s.r)

/-- A single transition reads only the control and one tape symbol.
The return sweep carries each column back one square. At the far end
an extra column is retained precisely when it is nonempty. -/
def trans (M : Table N k) : Ctrl N k → Option (Cell k) →
    Ctrl N k × Option (Cell k) × Dir
  | (.last q a z,_),_ =>
    let e := slide a (some z) emptyCell emptyCell
    ((.back q, if e = emptyCell then none else some e),none,some false)
  | (.back q,x),some y => ((.back q,some y),x,some false)
  | (.back q,x),none => ((.ready q,none),x,none)
  | (q,_),x =>
    let z := WG.Single.delta M q x
    ((z.1,none),z.2)

def step (M : Table N k) (s : Tape N k) : Tape N k :=
  let z := trans M s.1 (s.2.2 0)
  match z.2.2 with
  | none => (z.1,s.2.1,front z.2.1 (rest s.2.2))
  | some true => (z.1,front z.2.1 s.2.1,rest s.2.2)
  | some false => (z.1,rest s.2.1,front (s.2.1 0) (front z.2.1 (rest s.2.2)))

def run (M : Table N k) : ℕ → Tape N k → Tape N k
  | 0,s => s
  | n+1,s => run M n (step M s)

def moveBy (M : Table N k) (s : Tape N k) :=
  Motion.delta (trans M s.1 (s.2.2 0)).2.2

def head (M : Table N k) : ℕ → Tape N k → ℤ
  | 0,_ => 0
  | n+1,s => moveBy M s + head M n (step M s)

theorem run_add (M : Table N k) (a b : ℕ) (s : Tape N k) :
    run M (a+b) s = run M b (run M a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add,run]
  | succ a ih => rw [Nat.succ_add,run,ih,run]

theorem head_add (M : Table N k) (a b : ℕ) (s : Tape N k) :
    head M (a+b) s = head M a s + head M b (run M a s) := by
  induction a generalizing s with
  | zero => rw [Nat.zero_add,head,run,zero_add]
  | succ a ih => rw [Nat.succ_add,head,ih,head,run,add_assoc]

theorem head_time (M : Table N k) (n : ℕ) (s : Tape N k) :
    -(n:ℤ) ≤ head M n s ∧ head M n s ≤ (n:ℤ) := by
  induction n generalizing s with
  | zero => simp [head]
  | succ n ih =>
    specialize ih (step M s)
    have mv : -1 ≤ moveBy M s ∧ moveBy M s ≤ 1 := by
      unfold moveBy
      generalize (trans M _ _).2.2 = d
      rcases d with _ | (_|_) <;> decide
    rw [head]; omega

def Path (M : Table N k) (n : ℕ) (s t : Tape N k) (d : ℤ) :=
  run M n s = t ∧ head M n s = d

theorem Path.join {M : Table N k} {n m : ℕ} {s t u : Tape N k} {d e : ℤ}
    (p : Path M n s t d) (q : Path M m t u e) : Path M (n+m) s u (d+e) := by
  exact ⟨by rw [run_add,p.1,q.1],by rw [head_add,p.1,p.2,q.2]⟩

theorem Path.single {M : Table N k} {s t : Tape N k} {d : ℤ}
    (h : step M s = t) (e : moveBy M s = d) : Path M 1 s t d :=
  ⟨h,by rw [head,e,head,add_zero]⟩

private theorem replay {M : Table N k} {s : State N k}
    (e : trans M (s.q,none) (s.r 0) =
      (((WG.Single.delta M s.q (s.r 0)).1, none), (WG.Single.delta M s.q (s.r 0)).2)) :
    step M (lift s) = lift (WG.Single.step M s) := by
  simp only [step,WG.Single.step,lift,e]
  cases (WG.Single.delta M s.q (s.r 0)).2.2 with
  | none => rfl
  | some b => cases b <;> rfl

theorem right (M : Table N k) (c : Config N k) (n : ℕ) (hq : c.pc.val ≠ N)
    (i : ℕ) (hi : i < n) :
    Path M (i+1) (lift (pack c n)) (lift (sweepState M c n i)) (i+1) := by
  induction i with
  | zero =>
    apply Path.single
    · rw [replay (by simp only [pack,trans])]
      exact congrArg lift (WG.Single.rightSweep M c n hq 0 hi)
    simp only [moveBy,lift,pack,trans,WG.Single.delta,ite_eq_right hq]
    rfl
  | succ i ih =>
    have step1 : Path M 1 (lift (sweepState M c n i)) (lift (sweepState M c n (i+1))) 1 := by
      apply Path.single
      · rw [replay (by simp only [sweepState,trans])]
        have h := WG.Single.rightSweep M c n hq (i+1) hi
        rw [WG.Single.chain,WG.Single.rightSweep M c n hq i (by omega)] at h
        exact congrArg lift h
      simp only [moveBy,lift,sweepState,trans,WG.Single.head _ hi,WG.Single.delta]
      rfl
    simpa only [Nat.cast_succ] using (ih (by omega)).join step1

#print axioms finite_ctrl
#print axioms run_add
#print axioms head_add
#print axioms head_time
#print axioms Path.join
#print axioms right
end FastLaw.TM.ST
