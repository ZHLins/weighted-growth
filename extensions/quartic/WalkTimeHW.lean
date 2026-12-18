import WalkTime

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen WG.Multi

/-- A lower bound witnessed by a physical configuration with a nonterminal
program counter. The code can be embedded in a larger compiled program. -/
def Delay (p : Op) (s : Store) (n : ℕ) : Prop :=
  ∀ (N k a e : ℕ) (P : ℕ → Instr), Covers P p a e → a + size p ≤ N → width p ≤ k →
    ∃ t ≥ n, (run (table N k P) t (snap N k a s)).pc.val ≠ N

variable {p q : Op} {s t : Store} {n m : ℕ} {x y : Bits}

theorem Delay.first (h : Delay p s n) (q : Op) : Delay (.seq p q) s n := by
  intro N k a e P c u v
  simp only [size,width] at u v
  have left : Covers P p a (a+size p) := by
    intro j l r
    rw [c j l (by rw [size];omega),emit]
    exact ite_eq_left r
  exact h N k _ _ _ left (by omega) (by omega)

theorem Delay.after (h : Delay q t n) (r : Runs p s t m) : Delay (.seq p q) s n := by
  intro N k a e P c u v
  simp only [size,width] at u v
  have left : Covers P p a (a+size p) := by
    intro j l rr
    rw [c j l (by rw [size];omega),emit]
    exact ite_eq_left rr
  have right : Covers P q (a + size p) e := by
    intro j l rr
    rw [c j (by omega) (by rw [size]; omega),emit]
    exact ite_eq_right (Nat.not_lt_of_ge l)
  obtain ⟨i,_,f⟩ := WG.Multi.compiled (N:=N) (k:=k) r left (by omega) (by omega)
  obtain ⟨j,hj,rj⟩ := h N k _ _ _ right (by omega) (by omega)
  exact ⟨i+j,by omega,by rw [run_add,f];exact rj⟩

theorem Delay.yes (h : Delay p s n) {i : ℕ} (b : top s i = true) (q : Op) :
    Delay (.cond i p q) s n := by
  intro N k a e P c u v
  simp only [size,width] at u v
  have left : Covers P p (a+1) e := by
    intro j l r
    rw [c j (by omega) (by rw [size];omega),emit]
    simp only [ite_eq_right (show j ≠ a by omega),ite_eq_left r]
  have f := c a le_rfl (by rw [size];omega)
  simp only [emit,ite_true] at f
  have g := WG.Multi.test s (N:=N) (k:=k) (by omega) (by omega) f
  simp only [b,ite_true] at g
  obtain ⟨j,hj,rj⟩ := h N k _ _ _ left (by omega) (by omega)
  exact ⟨j+1,by omega,by rw [run,g];exact rj⟩

theorem Trail.return_pc (h : Trail p x y n)
    {N k a e : ℕ} {P : ℕ → Instr} (c : Covers P (.loop 0 (act p)) a e)
    (u : a + size (.loop 0 (act p)) ≤ N) (v : width (.loop 0 (act p)) ≤ k) :
    ∃ t ≥ n, run (table N k P) t (snap N k a (init x)) = snap N k a (init y) := by
  simp only [size,width] at u v
  have body : Covers P (act p) (a+1) a := by
    intro j l r
    rw [c j (by omega) (by rw [size];omega),emit]
    simp only [ite_eq_right (show j ≠ a by omega)]
  have f := c a le_rfl (by rw [size];omega)
  simp only [emit,ite_true] at f
  induction h with
  | nil => exact ⟨0,le_rfl,rfl⟩
  | less _ b ih =>
    obtain ⟨j,hj,rj⟩ := ih
    exact ⟨j,b.trans hj,rj⟩
  | @step x y z n m bit r _ ih =>
    have g := WG.Multi.test (init x) (N:=N) (k:=k) (by omega) (by omega) f
    simp only [bit,ite_true] at g
    obtain ⟨i,_,ri⟩ := WG.Multi.compiled (N:=N) (k:=k) r body (by omega) (by omega)
    obtain ⟨j,hj,rj⟩ := ih
    exact ⟨i+j+1,by omega,by rw [run,g,run_add,ri,rj]⟩

theorem Trail.delay (h : Trail p x y n) :
    Delay (.loop 0 (act p)) (init x) n := by
  intro N k a e P c u v
  obtain ⟨j,hj,rj⟩ := h.return_pc c u v
  rw [size] at u
  exact ⟨j,hj,by rw [rj];simp only [snap,point];omega⟩

theorem Trail.solve_delay (h : Trail p (call x ++ [false]) y n) :
    Delay (solve p) (init (digits x ++ [false])) n :=
  (h.delay.first (.pop 0)).after (literal [true,true] (digits x ++ [false]))

open WG.Valid (cap guarded first framing graft_run relabel up stableGuard)

theorem Delay.guard {z : Bits} (h : Delay p (init (digits z)) n) (hw : 1 < width p) :
    ∃ j ≥ n, (run (guarded p hw) j (WG.Valid.first p z)).pc.val ≠ cap p := by
  have c : Covers (compile p) p 0 (size p) := by
    intro j _ r
    exact ite_eq_left (show j < size p by omega)
  obtain ⟨j,hj,u⟩ := h (size p) (width p) _ _ _ c (by omega) le_rfl
  change (run (machine p) j (boot p (init (digits z)))).pc.val ≠ size p at u
  refine ⟨12*z.length+4+j,by omega,?_⟩
  rw [run_add,framing,graft_run]
  simp only [relabel,up,cap,ne_eq,Nat.add_left_cancel_iff]
  exact u

theorem strict_lower {N k : ℕ} {M : Table N k} {c : Config N k}
    (fix : ∀ d, d.pc.val = N → WG.Multi.next M d = d)
    (h : (run M n c).pc.val ≠ N) (e : (run M m c).pc.val = N) : n < m := by
  by_contra! le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [run_add] at h
  have z (i : ℕ) : run M i (run M m c) = run M m c := by
    induction i with
    | zero => rfl
    | succ i ih => rw [run,fix _ e,ih]
  exact h (by rw [z,e])

theorem Delay.multi {z : Bits} (h : Delay p (init (digits z)) n) (hw : 1 < width p)
    (e : (run (guarded p hw) m (WG.Valid.first p z)).pc.val = cap p) : n < m := by
  obtain ⟨j,hj,r⟩ := h.guard hw
  exact hj.trans_lt (strict_lower (stableGuard hw) r e)

/-- At a source time with a nonterminal control, the single tape also
has a nonterminal control at some physical time no smaller than that
source time. No upper estimate for the number of visited cells is needed. -/
theorem single_active {N k : ℕ} {M : Table N k} {c : Config N k}
    (fix : ∀ d, d.pc.val = N → WG.Multi.next M d = d)
    (h : (run M n c).pc.val ≠ N) (hm : 0 < m) (sz : WG.Single.Small c m) :
    ∃ t ≥ n, ∀ b, (ST.run M t (ST.lift (WG.Single.pack c m))).1.1 ≠ .done b := by
  induction n generalizing c m with
  | zero => exact ⟨0,le_rfl,fun _ => by simp [ST.run,ST.lift,WG.Single.pack]⟩
  | succ n ih =>
    have live : c.pc.val ≠ N := fun e =>
      (strict_lower (M:=M) (m:=0) fix h e).not_ge (Nat.zero_le _)
    let d := WG.Multi.next M c
    obtain ⟨l,_,r⟩ := ST.fit_bounds M c m (m+1) hm (Nat.le_succ _)
      sz (WG.Single.grows M c m hm sz)
    obtain ⟨t,lt,a⟩ := ih (c:=d) (m:=ST.fit d m) h (hm.trans_le l) r
    exact ⟨2*m+3+t,by omega,by rw [ST.run_add,(ST.cycle M c m live hm sz).1];exact a⟩

theorem Delay.single {z : Bits} (h : Delay p (init (digits z)) n) (hw : 1 < width p)
    {b : Bool} (e : ST.result p hw z m = .done b) : n < m := by
  obtain ⟨j,hj,r⟩ := h.guard hw
  obtain ⟨t,ht,active⟩ := single_active (stableGuard hw) r
    (lt_of_lt_of_le Nat.one_pos (le_max_left 1 z.length)) (WG.Single.small_input p z)
  by_contra! le
  have g := ST.sustain (M:=guarded p hw) (s:=ST.run (guarded p hw) m (ST.lift (WG.Valid.loadRaw p z))) e (1+t-m)
  rw [← ST.run_add,Nat.add_sub_of_le (by omega),ST.run_add,(ST.boot_step p hw z).1] at g
  exact active b g

#print axioms single_active
#print axioms Delay.single
#print axioms Trail.return_pc
#print axioms Trail.solve_delay
#print axioms Delay.first
#print axioms Delay.after
#print axioms Delay.yes
#print axioms Delay.multi
end FastLaw.TM.Search
