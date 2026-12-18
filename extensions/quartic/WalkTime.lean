import CounterCompile

namespace FastLaw.TM.Search
open WG.Tape WG.Input WG.Gen
local infixr:65 " ~~ " => Op.seq

/-- A prefix of the actual interpreter loop. At least n iterations
have been taken, each with an execution of the loop body. -/
inductive Trail (p : Op) : Bits → Bits → ℕ → Prop where
  | nil {x} : Trail p x x 0
  | step {x y z n m} : top (init x) 0 = true →
      Runs (act p) (init x) (init y) m → Trail p y z n → Trail p x z (n+1)
  | less {x y n m} : Trail p x y n → m ≤ n → Trail p x y m

variable {p : Op} {R : Bits → Bits → Prop} {x y z l r : Bits}
  {a g : Bool} {n m W P : ℕ}

theorem Trail.join (u : Trail p x y n) (v : Trail p y z m) : Trail p x z (n+m) := by
  induction u with
  | nil => rwa [Nat.zero_add]
  | step h e _ ih => rw [Nat.succ_add]; exact .step h e (ih v)
  | less _ e ih => exact .less (ih v) (Nat.add_le_add_right e _)

theorem Trail.leaf (h : Serves p W P R) (e : R x (tip a)) (s : Bits) :
    Trail p (call x ++ s) (ret a ++ s) 1 := by
  obtain ⟨_,run⟩ := ((h _ _ e).2 s).runs
  have u := (Case.emit_pass a).thenDo ((literal [true,false]).keep [a])
  have v := no (p:=.pop 0 ~~ peel ~~ start) ((cut false _).thenDo u)
  have t := (cut true _).thenDo v
  exact .step rfl (.seq (cut true (true :: digits x) s) (.yes rfl
    (.seq (cut true (digits x) s) (.seq run (t s))))) .nil

theorem Trail.node (h : Serves p W P R) (e : R x (fork g l r)) (s : Bits) :
    Trail p (call x ++ s) (call l ++ (wait g r ++ s)) 1 := by
  obtain ⟨_,run⟩ := ((h _ _ e).2 s).runs
  have u := (peel_ok l (g::r)).thenDo ((literal [true,true]).keep _)
  have v := yes (q:=.pop 0 ~~ Case.emit ~~ report) ((cut true _).thenDo u)
  have t := (cut true _).thenDo v
  rw [← List.append_assoc]
  exact .step rfl (.seq (cut true (true :: digits x) s) (.yes rfl
    (.seq (cut true (digits x) s) (.seq run (t s))))) .nil

theorem Trail.back (p : Op) (a g : Bool) (r s : Bits) :
    Trail p (ret a ++ (wait g r ++ s)) (afterVal a g r ++ s) 1 := by
  rw [← List.append_assoc]
  exact .step rfl (on_return p a g r s) .nil

/-- The subtree being checked need not be exhaustively visited.
The continuation is precisely the one chosen by the short circuit. -/
theorem LTree.trace (h : Serves p W P R) (v : LTree R n x a) (s : Bits) :
    Trail p (call x ++ s) (ret a ++ s) 0 := by
  induction v generalizing s with
  | larger _ _ ih => exact ih s
  | leaf e => exact (Trail.leaf h e s).less (Nat.zero_le _)
  | @node _ _ g l r a b e _ _ il ir =>
    have pre := ((Trail.node h e s).join (il (wait g r ++ s))).join (Trail.back p a g r s)
    unfold afterVal at pre
    unfold gate
    by_cases ne : a = g
    · rw [ite_eq_left ne] at pre ⊢
      exact pre.less (Nat.zero_le _)
    rw [ite_eq_right ne] at pre ⊢
    exact (pre.join (ir s)).less (Nat.zero_le _)

namespace Game
open WG.Bin (val val_lt)
variable {I : Type} (G : Game I)

theorem check_tree (ok : G.Spec) (i : I) (v : Bits) (hv : v.length = G.size i) :
    LTree (G.counterEdges (G.cost i) (G.size i)) (2*G.rank i+1)
      (G.addr i (false::v)) (G.check i v) := by
  have edge : G.counterEdges (G.cost i) (G.size i) (G.addr i (false::v)) (G.finish i v) :=
    ⟨i,_,rfl,rfl,Or.inr (by simp [hv]),rfl,rfl⟩
  rcases ok.2 i v hv with eq|⟨l,r,cl,cr,sl,sr,pl,pr,fin,vv⟩
  · rw [eq] at edge
    exact .leaf edge
  have left := G.counter_build ok l
  have right := G.counter_build ok r
  rw [cl,sl] at left
  rw [cr,sr] at right
  rw [fin] at edge
  rw [vv,show (G.answer l && G.answer r) = gate false (G.answer l) (G.answer r)
        by cases G.answer l <;> rfl]
  exact .node edge (left.larger (by omega)) (right.larger (by omega))

theorem failed_guess (ok : G.Spec) (i : I) (neg : G.answer i = false)
    (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    (v : Bits) (hv : v.length = G.size i)
    (e : G.counterEdges (G.cost i) (G.size i) x (G.splitAtWord i v)) (s : Bits) :
    Trail p (call x ++ s) (call (G.addr i (true::v)) ++ s) 2 := by
  have no : G.check i v = false := Bool.eq_false_iff.mpr fun b =>
    Bool.false_ne_true (neg.symm.trans ((ok.1 i).mpr ⟨v,hv,b⟩))
  have t := G.check_tree ok i v hv
  rw [no] at t
  have a := Trail.node h e s
  exact (a.join (t.trace h _)).join (Trail.back p false true _ s)

theorem failed_tail (ok : G.Spec) (i : I) (neg : G.answer i = false)
    (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    (s : Bits) (n : ℕ) (hn : n < 2^G.size i) :
    Trail p (call (G.addr i (true :: fixed (G.size i) n)) ++ s) (ret false ++ s) (2*n+1) := by
  have current (w : ℕ) : G.counterEdges (G.cost i) (G.size i)
      (G.addr i (true :: fixed (G.size i) w)) (G.smallerWords i (fixed (G.size i) w)) :=
    ⟨i,_,rfl,rfl,Or.inr (by simp),rfl,rfl⟩
  induction n with
  | zero =>
    have e := current 0
    rw [smallerWords,fixed_exact hn,ite_eq_left rfl] at e
    exact Trail.leaf h e s
  | succ n ih =>
    have e := current (n+1)
    rw [smallerWords,fixed_exact hn,ite_eq_right (Nat.succ_ne_zero _),fixed_length,
        Nat.add_sub_cancel] at e
    have u := G.failed_guess ok i neg h _ (fixed_length ..) e s
    exact (u.join (ih (by omega))).less (by omega)

/-- A negative existential answer rules out an early successful return.
Even if every inner test short-circuits, the counter still runs through
all words. This lower bound is on executed outer loop iterations. -/
theorem failed_search (ok : G.Spec) (i : I) (neg : G.answer i = false)
    (h : Serves p W P (G.counterEdges (G.cost i) (G.size i))) (s : Bits) :
    Trail p (call (G.root i) ++ s) (ret false ++ s) (2*(2^G.size i)+1) := by
  let top := un (G.size i)
  have len : top.length = G.size i := List.length_replicate ..
  have count : val top + 1 = 2^G.size i := by
    suffices ∀ m, val (un m) + 1 = 2^m from this _
    intro m
    unfold un
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,WG.Bin.val_high,pow_succ];omega
  have e : G.counterEdges (G.cost i) (G.size i) (G.root i) (G.splitAtWord i top) :=
    ⟨i,[],rfl,rfl,Or.inl rfl,rfl,rfl⟩
  have t := G.failed_tail ok i neg h s (val top) (by omega)
  rw [← fixed_unique top len rfl] at t
  exact ((G.failed_guess ok i neg h top len e s).join t).less (by omega)

#print axioms check_tree
#print axioms failed_guess
#print axioms failed_tail
#print axioms failed_search
end Game
end FastLaw.TM.Search
