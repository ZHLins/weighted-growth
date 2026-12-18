import ZeroSize

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen

/-- A run with one marked store. Endpoints may be marked, and the mark
may occur in either subrun of a sequence or an unfolded loop. -/
inductive Visit (v : Store) : Op → Store → Store → ℕ → Prop where
  | start {p t n} : Runs p v t n → Visit v p v t n
  | finish {p s n} : Runs p s v n → Visit v p s v n
  | seqLeft {x y s t u n m} : Visit v x s t n → Runs y t u m → Visit v (.seq x y) s u (n+m+1)
  | seqRight {x y s t u n m} : Runs x s t n → Visit v y t u m → Visit v (.seq x y) s u (n+m+1)
  | yes {i x y s t n} : top s i = true → Visit v x s t n → Visit v (.cond i x y) s t (n+1)
  | no {i x y s t n} : top s i = false → Visit v y s t n → Visit v (.cond i x y) s t (n+1)
  | moreLeft {i x s t u n m} : top s i = true → Visit v x s t n → Runs (.loop i x) t u m →
      Visit v (.loop i x) s u (n+m+1)
  | moreRight {i x s t u n m} : top s i = true → Runs x s t n → Visit v (.loop i x) t u m →
      Visit v (.loop i x) s u (n+m+1)
  | le {x s t n m} : Visit v x s t n → n ≤ m → Visit v x s t m

variable {p : Op} {s t v : Store} {n : ℕ}

theorem Visit.runs (h : Visit v p s t n) : Runs p s t n := by
  induction h with
  | start r => exact r
  | finish r => exact r
  | seqLeft _ r ih => exact ih.seq r
  | seqRight r _ ih => exact r.seq ih
  | yes e _ ih => exact Runs.yes e ih
  | no e _ ih => exact Runs.no e ih
  | moreLeft e _ r ih => exact Runs.more e ih r
  | moreRight e r _ ih => exact Runs.more e r ih
  | le _ bound ih => exact ih.le bound

theorem Visit.cells (h : Visit v p s t n) (j : ℕ) :
    (v j).length ≤ (s j).length + n := by
  induction h with
  | start _ => exact Nat.le_add_right _ _
  | finish r => exact FastLaw.TM.cells r j
  | seqLeft _ _ ih => omega
  | seqRight r _ ih => have := FastLaw.TM.cells r j; omega
  | yes _ _ ih => omega
  | no _ _ ih => omega
  | moreLeft _ _ _ ih => omega
  | moreRight _ r _ ih => have := FastLaw.TM.cells r j; omega
  | le _ _ ih => omega

/-- Strip time padding from the outermost command. -/
private def Shape : Op → Store → Store → ℕ → Prop
  | .skip, a, b, k => b = a ∧ k = 1
  | .push j z, a, b, k => b = put a j (z::a j) ∧ k = 1
  | .pop j, a, b, k => b = put a j (a j).tail ∧ k = 1
  | .seq x y, a, b, k => ∃ u n m, Runs x a u n ∧ Runs y u b m ∧ k = n+m+1
  | .cond j x y, a, b, k => ∃ n, Runs (if top a j then x else y) a b n ∧ k = n+1
  | .loop j x, a, b, k =>
    (top a j = false ∧ b = a ∧ k = 1) ∨
    (top a j = true ∧ ∃ u n m, Runs x a u n ∧ Runs (.loop j x) u b m ∧ k = n+m+1)

private theorem shape_run (r : Runs p s t n) : ∃ k ≤ n, Shape p s t k := by
  induction r with
  | skip => exact ⟨_,le_rfl,rfl,rfl⟩
  | push => exact ⟨_,le_rfl,rfl,rfl⟩
  | pop => exact ⟨_,le_rfl,rfl,rfl⟩
  | seq a b => exact ⟨_,le_rfl,_,_,_,a,b,rfl⟩
  | yes e a =>
    refine ⟨_,le_rfl,_,?_,rfl⟩
    rwa [ite_eq_left e]
  | no e a =>
    refine ⟨_,le_rfl,_,?_,rfl⟩
    rwa [ite_eq_right (by simp only [e,Bool.false_eq_true,not_false_eq_true])]
  | stop e => exact ⟨_,le_rfl,Or.inl ⟨e,rfl,rfl⟩⟩
  | more e a b => exact ⟨_,le_rfl,Or.inr ⟨e,_,_,_,a,b,rfl⟩⟩
  | le _ b ih =>
    obtain ⟨k,hk,sk⟩ := ih
    exact ⟨k,hk.trans b,sk⟩

theorem runs_output_unique {t' : Store} {m : ℕ} (r : Runs p s t n) (r' : Runs p s t' m) :
    t' = t := by
  induction r generalizing t' m with
  | skip | push | pop =>
    obtain ⟨_,_,e⟩ := shape_run r'
    exact e.1
  | seq _ _ ih jh =>
    obtain ⟨_,_,_,_,_,a,b,_⟩ := shape_run r'
    rw [ih a] at b
    exact jh b
  | yes e _ ih =>
    obtain ⟨_,_,_,a,_⟩ := shape_run r'
    rw [ite_eq_left e] at a
    exact ih a
  | no e _ ih =>
    obtain ⟨_,_,_,a,_⟩ := shape_run r'
    simp only [e,Bool.false_eq_true,ite_false] at a
    exact ih a
  | stop e =>
    obtain ⟨_,_,h⟩ := shape_run r'
    rcases h with ⟨_,u,_⟩ | ⟨f,_⟩
    · exact u
    · simp only [e,Bool.false_eq_true] at f
  | more e _ _ ih jh =>
    obtain ⟨_,_,h⟩ := shape_run r'
    rcases h with ⟨f,_⟩ | ⟨_,_,_,_,a,b,_⟩
    · simp only [e,Bool.true_eq_false] at f
    · rw [ih a] at b
      exact jh b
  | le _ _ ih => exact ih r'

/-- Changing the budget of the same terminating program preserves the
marked store, even when the alternative derivation uses a smaller budget. -/
theorem Visit.transfer {t' : Store} {m : ℕ} (h : Visit v p s t n) (r : Runs p s t' m) :
    Visit v p s t' m := by
  induction h generalizing t' m with
  | start _ => exact .start r
  | finish u =>
    have eq := runs_output_unique u r
    rw [eq] at r ⊢
    exact .finish r
  | seqLeft _ _ ih =>
    obtain ⟨_,hk,_,_,_,a,b,rfl⟩ := shape_run r
    exact .le (.seqLeft (ih a) b) hk
  | seqRight u _ ih =>
    obtain ⟨_,hk,_,_,_,a,b,rfl⟩ := shape_run r
    have eq := runs_output_unique u a
    rw [eq] at a b
    exact .le (.seqRight a (ih b)) hk
  | yes e _ ih =>
    obtain ⟨_,hk,_,a,rfl⟩ := shape_run r
    rw [ite_eq_left e] at a
    exact .le (.yes e (ih a)) hk
  | no e _ ih =>
    obtain ⟨_,hk,_,a,rfl⟩ := shape_run r
    simp only [e,Bool.false_eq_true,ite_false] at a
    exact .le (.no e (ih a)) hk
  | moreLeft e _ _ ih =>
    obtain ⟨_,hk,sh⟩ := shape_run r
    rcases sh with ⟨f,_⟩ | ⟨_,_,_,_,a,b,rfl⟩
    · simp only [e,Bool.true_eq_false] at f
    · exact .le (.moreLeft e (ih a) b) hk
  | moreRight e u _ ih =>
    obtain ⟨_,hk,sh⟩ := shape_run r
    rcases sh with ⟨f,_⟩ | ⟨_,_,_,_,a,b,rfl⟩
    · simp only [e,Bool.true_eq_false] at f
    · have eq := runs_output_unique u a
      rw [eq] at a b
      exact .le (.moreRight e a (ih b)) hk
  | le _ _ ih => exact ih r

private theorem input_stack (x : Bits) (j : ℕ) : (init x j).length ≤ x.length := by
  change (put (fun _ => []) 0 x j).length ≤ _
  by_cases h : j = 0
  · rw [h,set_here]
  · rw [set_away _ (Ne.symm h)]
    exact Nat.zero_le _

private theorem overhead_bound (c K a : ℕ) :
    c*(a+1)^K + (2*a+1) ≤ (c+2)*(a+1)^(K+1) := by
  have p : c*(a+1)^K ≤ c*(a+1)^(K+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos a) (Nat.le_succ _))
  have q : a+1 ≤ (a+1)^(K+1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [Nat.add_mul c 2]
  omega

variable {c K d : ℕ} {hd : 0 < d} {x : Bits}

/-- A bound for programs that materialize a full-width stack at some point.
The hypothesis on the marked store is essential. -/
theorem visit_width_lower (h : max (c+2).size (K+1) ≤ d)
    (src : x = (zeroCase d hd).bits ∨ x = digits (zeroCase d hd).bits)
    (run : Visit v p (init x) t n)
    (wide : ∃ j, (zeroCase d hd).precision ≤ (v j).length) :
    c*((zeroCase d hd).bits.length+1)^K < n := by
  obtain ⟨j,w⟩ := wide
  have len : x.length ≤ 2*(zeroCase d hd).bits.length+1 := by
    rcases src with rfl | rfl
    · omega
    · exact (digits_len _).le
  have upper := (w.trans (run.cells j)).trans
    (Nat.add_le_add_right ((input_stack x j).trans len) n)
  have lower := (overhead_bound c K _).trans_lt (zero_precision_threshold (c+2) (K+1) d hd h)
  omega

/-- Once a width witness is known for any execution, every time bound
on the same program and input pays the lower bound. -/
theorem all_runs_width_lower (h : max (c+2).size (K+1) ≤ d)
    (src : x = (zeroCase d hd).bits ∨ x = digits (zeroCase d hd).bits)
    (seen : ∃ v t k, Visit v p (init x) t k ∧ ∃ j, (zeroCase d hd).precision ≤ (v j).length)
    (run : Runs p (init x) t n) :
    c*((zeroCase d hd).bits.length+1)^K < n := by
  obtain ⟨_,_,_,mark,wide⟩ := seen
  exact visit_width_lower h src (mark.transfer run) wide

theorem runs_width_lower (h : max (c+2).size (K+1) ≤ d)
    (src : x = (zeroCase d hd).bits ∨ x = digits (zeroCase d hd).bits)
    (run : Runs p (init x) t n)
    (wide : ∃ j, (zeroCase d hd).precision ≤ (t j).length) :
    c*((zeroCase d hd).bits.length+1)^K < n :=
  visit_width_lower h src (.finish run) wide

theorem fixed_stage_lower (h : max (c+2).size (K+1) ≤ d)
    (src : x = (zeroCase d hd).bits ∨ x = digits (zeroCase d hd).bits)
    (run : Visit v p (init x) t n)
    {j z : ℕ} {l r : Bits} (written : v j = l ++ fixed (zeroCase d hd).precision z ++ r) :
    c*((zeroCase d hd).bits.length+1)^K < n := by
  refine visit_width_lower h src run ⟨j,?_⟩
  rw [written,List.length_append,List.length_append,fixed_length]
  omega

/-- Apply the pass to its empty suffix. This covers every witness for
the unary-width component of Case.prec. -/
theorem prec_pass_lower (h : max (c+2).size (K+1) ≤ d)
    (pass : Pass p (digits (zeroCase d hd).bits) (digits (un (zeroCase d hd).precision)) n) :
    c*((zeroCase d hd).bits.length+1)^K < n := by
  have run := pass []
  rw [List.append_nil,List.append_nil] at run
  refine runs_width_lower h (.inr rfl) run ⟨0,?_⟩
  change (zeroCase d hd).precision ≤ (digits (un (zeroCase d hd).precision)).length
  rw [digits_len,show (un (zeroCase d hd).precision).length = (zeroCase d hd).precision
    from List.length_replicate]
  omega

theorem prec_witness_not_poly {time : Case → ℕ}
    (witness : ∀ i : Case, Pass p (digits i.bits) (digits (un i.precision)) (time i)) :
    ¬ ∃ c K : ℕ, ∀ i : Case, time i ≤ c*(i.bits.length+1)^K := by
  rintro ⟨c,K,bound⟩
  let d := max (c+2).size (K+1)
  have hd : 0 < d := lt_of_lt_of_le (Nat.succ_pos K) (le_max_right _ _)
  exact (prec_pass_lower (c := c) (K := K) (d := d) (hd := hd) le_rfl
    (witness (zeroCase d hd))).not_ge (bound (zeroCase d hd))

#print axioms Visit.runs
#print axioms Visit.cells
#print axioms runs_output_unique
#print axioms Visit.transfer
#print axioms all_runs_width_lower
#print axioms visit_width_lower
#print axioms runs_width_lower
#print axioms fixed_stage_lower
#print axioms prec_pass_lower
#print axioms prec_witness_not_poly
end FastLaw.TM
