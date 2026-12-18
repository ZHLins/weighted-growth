import STFixed

namespace FastLaw.TM.ST
open WG.Multi
open WG.Single (Control Cell Act Ray State front rest blank emptyCell slide
  pack sweepState written rray lray col act posted prior restoreRay tail_r)

variable {N k : ℕ}

/-- During a return the current head is i positions to the right of the
fixed origin. Column i is carried in the control, or omitted at the
right boundary. The cell immediately to its left holds column i-1. -/
def back (c : Config N k) (w i : ℕ) : Tape N k :=
  ((.back c.pc,rray (col c) w i 0),rest (lray (col c) i),
    front (lray (col c) i 0) (rray (col c) w (i+1)))

theorem left (M : Table N k) (c : Config N k) (w i : ℕ) (hi : i ≤ w) :
    Path M (i+1) (back c w i) (lift (pack c w)) (-(i:ℤ)) := by
  induction i with
  | zero =>
    apply Path.single
    · change (((.ready c.pc,none),blank,
          front (rray (col c) w 0 0) (rray (col c) w (0+1))) : Tape N k) = _
      rw [← tail_r,restoreRay]
      rfl
    rfl
  | succ i ih =>
    have e : Path M 1 (back c w (i+1)) (back c w i) (-1) := by
      apply Path.single
      · have a := WG.Single.head (col c) (show i < w by omega)
        change (((.back c.pc,some (col c i)),rest (lray (col c) i),
          front (lray (col c) i 0)
            (front (rray (col c) w (i+1) 0) (rray (col c) w (i+1+1)))) : Tape N k) = _
        rw [← tail_r (col c) w (i+1),restoreRay,← a]
        rfl
      rfl
    have s := e.join (ih (by omega))
    rwa [Nat.add_comm 1,show -1+ -(i:ℤ) = -((i+1:ℕ):ℤ) by omega] at s

/-- Never increase the occupied width when the first omitted column
of the updated multitape configuration is blank. -/
def fit (c : Config N k) (n : ℕ) : ℕ := if col c n = emptyCell then n else n+1

theorem turn (M : Table N k) (c : Config N k) (m : ℕ) (h : WG.Single.Small c (m+1)) :
    let d := WG.Multi.next M c
    Path M 2 (lift (sweepState M c (m+1) m)) (back d (fit d (m+1)) (m+1)) 0 := by
  let d := WG.Multi.next M c
  let z := posted (act M c) (col c) m
  let mid : Tape N k := ((.last d.pc (act M c) z,none),lray (col d) (m+1),blank)
  have a : Path M 1 (lift (sweepState M c (m+1) m)) mid 1 := by
    have e := WG.Single.slide_eq M c m
    rw [h (m+1) le_rfl] at e
    apply Path.single
    · simp only [step,lift,sweepState,WG.Single.ended _ (le_refl (m+1)),blank,trans,
        WG.Single.delta,e]
      rfl
    simp only [moveBy,lift,sweepState,WG.Single.ended _ (le_refl (m+1)),blank,trans,WG.Single.delta]
    rfl
  have b : Path M 1 mid (back d (fit d (m+1)) (m+1)) (-1) := by
    have g := WG.Single.slide_eq M c (m+1)
    rw [prior,posted,h (m+1) le_rfl,h (m+1+1) (by omega)] at g
    have eq : slide (act M c) (some z) emptyCell emptyCell = col d (m+1) := g
    apply Path.single
    · let cr := if col d (m+1) = emptyCell then none else some (col d (m+1))
      have r : cr = rray (col d) (fit d (m+1)) (m+1) 0 := by
        unfold cr fit
        split
        · rw [WG.Single.ended _ le_rfl]; rfl
        exact (WG.Single.head _ (Nat.lt_succ_self _)).symm
      have e : fit d (m+1) ≤ m+1+1 := by unfold fit; split <;> omega
      simp only [step,mid,trans,eq,back,WG.Single.ended _ e]
      have q : front (k := k) none (rest blank) = blank := restoreRay blank
      rw [← r,q]
    rfl
  simpa only [add_neg_cancel] using a.join b

theorem fit_bounds (M : Table N k) (c : Config N k) (n h : ℕ)
    (hn : 0 < n) (le : n ≤ h) (r : WG.Single.Small c n)
    (s : WG.Single.Small (WG.Multi.next M c) h) :
    let d := WG.Multi.next M c
    n ≤ fit d n ∧ fit d n ≤ h ∧ WG.Single.Small d (fit d n) := by
  have g := WG.Single.grows M c n hn r
  dsimp only [fit]
  split
  · rename_i e
    refine ⟨le_rfl,le,fun j hj => ?_⟩
    rcases hj.eq_or_lt with rfl|a
    · exact e
    exact g j a
  · rename_i ne
    have := mt (s n) ne
    exact ⟨Nat.le_succ _,by omega,g⟩

theorem cycle (M : Table N k) (c : Config N k) (n : ℕ) (hq : c.pc.val ≠ N)
    (hn : 0 < n) (h : WG.Single.Small c n) :
    let d := WG.Multi.next M c
    Path M (2*n+3) (lift (pack c n)) (lift (pack d (fit d n))) 0 := by
  cases n with
  | zero => omega
  | succ m =>
    let d := WG.Multi.next M c
    have le : m+1 ≤ fit d (m+1) := by unfold fit; split <;> omega
    have t := ((right M c (m+1) hq m (Nat.lt_succ_self _)).join (turn M c m h)).join
      (left M d _ _ le)
    rw [show m+1+2+(m+1+1) = 2*(m+1)+3 by omega,
      show (m:ℤ)+1+0+ -((m+1:ℕ):ℤ) = 0 by omega] at t
    exact t

#print axioms left
#print axioms turn
#print axioms fit_bounds
#print axioms cycle
end FastLaw.TM.ST
