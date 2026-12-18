import FiniteBalls

/- The coefficient of X^j counts occurrences of the first letter with
   exactly j copies of the other letter on their left. -/
namespace LawBound
open Polynomial Constants
noncomputable section

def runs (w : List Bool) : ℂ[X] :=
  w.foldr (fun b P => if b then X * P else 1 + P) 0

theorem runs_nil : runs [] = 0 := rfl
theorem runs_false (w : List Bool) : runs (false :: w) = 1 + runs w := rfl
theorem runs_true (w : List Bool) : runs (true :: w) = X * runs w := rfl

theorem runs_degree (w : List Bool) : (runs w).natDegree ≤ w.count true := by
  induction w with
  | nil => simp [runs_nil]
  | cons b w ih =>
    cases b
    · rw [runs_false, List.count_cons_of_ne (by decide : false ≠ true)]
      exact (natDegree_add_le _ _).trans (max_le (by simp) ih)
    · rw [runs_true, List.count_cons_self]
      apply natDegree_mul_le.trans
      rw [natDegree_X]
      omega

theorem runs_at_zero (w : List Bool) : ∃ n : ℕ, (runs w).eval 0 = n := by
  induction w with
  | nil => exact ⟨0,by simp [runs_nil]⟩
  | cons b w ih =>
    cases b
    · obtain ⟨n,h⟩ := ih
      exact ⟨n+1, by simp [runs_false, h, add_comm]⟩
    · exact ⟨0,by simp [runs_true]⟩

theorem leading_false (w : List Bool) : (runs (false::w)).eval 0 ≠ 0 := by
  obtain ⟨n,h⟩ := runs_at_zero w
  rw [runs_false, eval_add, eval_one, h, add_comm, ← Nat.cast_succ]
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)

theorem runs_injective {u v : List Bool} (h : u.count true = v.count true)
    (e : runs u = runs v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      cases b
      · exact False.elim (leading_false v (by rw [← e, runs_nil, eval_zero]))
      · simp at h
  | cons a u ih =>
    cases v with
    | nil =>
      cases a
      · exact False.elim (leading_false u (by rw [e,runs_nil,eval_zero]))
      · simp at h
    | cons b v =>
      cases a <;> cases b
      · rw [runs_false,runs_false] at e
        rw [ih (v := v) (by simpa using h) (add_left_cancel e)]
      · exact False.elim (leading_false u (by rw [e]; simp [runs_true]))
      · exact False.elim (leading_false v (by rw [← e]; simp [runs_true]))
      · rw [runs_true,runs_true] at e
        rw [ih (v := v) (by simpa using h) (mul_left_cancel₀ X_ne_zero e)]

theorem roots_bound {u v : List Bool} (h : u.count true = v.count true)
    (hne : u ≠ v) (S : Finset ℂ) (he : ∀ z ∈ S, (runs u).eval z = (runs v).eval z) :
    S.card ≤ u.count true := by
  classical
  let P := runs u - runs v
  have hn : P ≠ 0 := fun eq => hne (runs_injective h (sub_eq_zero.mp eq))
  have sub : S ⊆ P.roots.toFinset := by
    intro z hz
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hn).mpr
    change (runs u - runs v).eval z = 0
    rw [eval_sub,he z hz,sub_self]
  refine (Finset.card_le_card sub).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' P).trans ((natDegree_sub_le _ _).trans ?_)))
  exact max_le (runs_degree u) ((runs_degree v).trans h.ge)

theorem common_flip {d : ℕ} {u v : List Bool} (law : Common ℚ d u v) :
    Common ℚ d (u.map Bool.not) (v.map Bool.not) := by
  intro s hs A h p mem
  rw [List.map_map,List.map_map]
  exact law s hs A h (p ∘ Bool.not) (fun i => mem _)

theorem counts_equal {d : ℕ} (hd : 0 < d) {u v : List Bool} (law : Common ℚ d u v) :
    u.count true = v.count true := by
  let a : Square ℚ d := Matrix.scalar (Fin d) (2:ℚ)
  let p := fun b : Bool => if b then a else (1 : Square ℚ d)
  let R : Subsemigroup (Square ℚ d) := {
    carrier := Set.range (fun n : ℕ => a^n)
    mul_mem' := by
      rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨i+j,pow_add _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two p)) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact ⟨0,pow_zero _⟩
    · exact ⟨1,pow_one _⟩
  have slow : WG.Journal.Subexp (two p) := by
    have eq := WG.Public.matrix (two p) hd (by decide)
    apply (WG.Journal.real_ball_iff _).mpr
    apply eq.1.mpr
    apply eq.2.mpr
    refine ⟨[false,true],[true,false],by decide,by decide,by decide,?_⟩
    intro f mem
    obtain ⟨m,hm⟩ := le (mem false)
    obtain ⟨n,hn⟩ := le (mem true)
    change a^m = f false at hm
    change a^n = f true at hn
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      ← hm,← hn,← pow_add,add_comm m n]
  have mem (i : Bool) : p i ∈ Subsemigroup.closure (Set.range (two p)) := by
    apply Subsemigroup.subset_closure
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have val (w : List Bool) : (w.map p).prod = a ^ w.count true := by
    induction w with
    | nil => simp
    | cons b w ih => cases b <;> simp [p,ih,pow_succ']
  have h := law 2 (by decide) _ slow p mem
  rw [val,val] at h
  unfold a at h
  rw [← map_pow,← map_pow] at h
  let i : Fin d := ⟨0,hd⟩
  have he := congrArg (fun M : Square ℚ d => M i i) h
  apply (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
  simpa [Matrix.scalar_apply] using he

#check runs_injective
#check roots_bound
#check counts_equal
#print axioms runs_injective
#print axioms roots_bound
#print axioms common_flip
#print axioms counts_equal
end
end LawBound
