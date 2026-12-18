import LocalCut

namespace FastLaw.TM.LocalCut

variable {K : Type} [Semiring K] {d a r : ℕ}

/-- The inserted occurrence of the factorized generator makes the
sandwich set closed, even though the middle word may be empty. -/
private theorem sandwich_mem
    (A : Fin a → Matrix (Fin d) (Fin d) K)
    (C : Matrix (Fin d) (Fin r) K) (R : Matrix (Fin r) (Fin d) K)
    (i : Fin a) (h : A i = C * R) (w : Fin 2 → List (Fin a))
    {z : Matrix (Fin r) (Fin r) K}
    (hz : z ∈ Subsemigroup.closure (Set.range (fun j => R * ((w j).map A).prod * C))) :
    ∃ v : List (Fin a), z = R * (v.map A).prod * C := by
  induction hz using Subsemigroup.closure_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    exact ⟨w j,rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u ++ i::v, by simp [h, Matrix.mul_assoc]⟩

private theorem sandwich_word
    (X : Bool → Matrix (Fin d) (Fin d) K)
    (C : Matrix (Fin d) (Fin r) K) (R : Matrix (Fin r) (Fin d) K)
    (u : List Bool) :
    ((u.map (fun b => C * R * X b)).prod) * C =
      C * (u.map (fun b => R * X b * C)).prod := by
  induction u with
  | nil => simp
  | cons b u ih =>
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,ih]
    simp only [List.map_cons,List.prod_cons,Matrix.mul_assoc]

/-- A free pair in a sandwich lifts to one in the original positive
semigroup. Prepend one common sandwich letter instead of cancelling C. -/
theorem lift_free
    (A : Fin a → Matrix (Fin d) (Fin d) K)
    (C : Matrix (Fin d) (Fin r) K) (R : Matrix (Fin r) (Fin d) K)
    (i : Fin a) (h : A i = C * R) (w : Bool → List (Fin a))
    (f : FreePair (fun b => R * ((w b).map A).prod * C)) :
    WG.Public.Free A := by
  let X := fun b => ((w b).map A).prod
  refine ⟨fun b => C * R * X b, ?_, ?_⟩
  · intro b
    apply (WG.Public.generated A _).mp
    refine ⟨i :: w b, by simp, ?_⟩
    rw [WG.Public.eval A _ (by simp), List.map_cons,List.prod_cons,h]
  · intro u v _ _ e
    have k := congrArg (fun z => z * C) e
    change (u.map (fun b => C * R * X b)).prod * C =
      (v.map (fun b => C * R * X b)).prod * C at k
    rw [sandwich_word,sandwich_word] at k
    have z := congrArg (fun t => R * X false * t) k
    apply (List.cons.inj (f (false::u) (false::v) (by simp) (by simp) ?_)).2
    simpa only [List.map_cons,List.prod_cons,Matrix.mul_assoc] using z

def Fails (p : Bool → Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ((FastLaw.pair r).1.map p).prod ≠ ((FastLaw.pair r).2.map p).prod

theorem lift_failure
    (A : Fin a → Matrix (Fin d) (Fin d) ℚ)
    (C : Matrix (Fin d) (Fin r) ℚ) (R : Matrix (Fin r) (Fin d) ℚ)
    (i : Fin a) (h : A i = C * R) (hr : 0 < r) (w : Bool → List (Fin a))
    (f : Fails (fun b => R * ((w b).map A).prod * C)) :
    WG.Public.Free A := by
  let p := fun b => R * ((w b).map A).prod * C
  let q := fun j : Fin 2 => w (decide (j = 1))
  let T := fun j : Fin 2 => R * ((q j).map A).prod * C
  have member (b : Bool) : p b ∈ Subsemigroup.closure (Set.range T) := by
    apply Subsemigroup.subset_closure
    cases b
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have free : WG.Public.Free T := by
    by_contra nf
    exact f ((FastLaw.fixed_iff T hr).mpr nf p member)
  obtain ⟨g,mem,fg⟩ := free
  choose u eq using fun b => sandwich_mem A C R i h q (mem b)
  exact lift_free A C R i h u (by rw [← funext eq]; exact fg)


theorem retained_lift {M : Type} [Monoid M] (A : Fin a → M) (B : Set (Fin a))
    (h : ∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) :
    WG.Public.Free A := by
  obtain ⟨p,hp,f⟩ := h
  have sub : A '' B ⊆ Set.range A := by
    rintro _ ⟨i,_,rfl⟩
    exact Set.mem_range_self _
  exact ⟨p,fun b => Subsemigroup.closure_mono sub (hp b),f⟩

/-- Stronger witness form with two nonempty middle words. -/
theorem free_iff_positive_test
    (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (hr : 0 < r) :
    WG.Public.Free A ↔
      (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
        ∃ i, i ∉ B ∧ ∃ w : Bool → List (Fin a), (∀ b, w b ≠ []) ∧
          Fails (fun b => R i * ((w b).map A).prod * C i) := by
  constructor
  · intro h
    rcases cut_strong A B C R fac h with h|⟨i,out,w,ne,f⟩
    · exact Or.inl h
    obtain ⟨_,_,neq,_⟩ := FastLaw.pair_spec r
    exact Or.inr ⟨i,out,w,ne,fun e => neq (f e)⟩
  · rintro (h|⟨i,out,w,_,f⟩)
    · exact retained_lift A B h
    exact lift_failure A (C i) (R i) i (fac i out) hr w f

/-- The test also works with empty middle words, without any extra
rank condition on the displayed rectangular factorization. -/
theorem free_iff_test
    (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) ℚ) (R : Fin a → Matrix (Fin r) (Fin d) ℚ)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (hr : 0 < r) :
    WG.Public.Free A ↔
      (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
        ∃ i, i ∉ B ∧ ∃ w : Bool → List (Fin a),
          Fails (fun b => R i * ((w b).map A).prod * C i) := by
  constructor
  · intro h
    rcases (free_iff_positive_test A B C R fac hr).mp h with h|⟨i,out,w,_,f⟩
    · exact Or.inl h
    exact Or.inr ⟨i,out,w,f⟩
  · rintro (h|⟨i,out,w,f⟩)
    · exact retained_lift A B h
    exact lift_failure A (C i) (R i) i (fac i out) hr w f

#print axioms lift_free
#print axioms lift_failure
#print axioms retained_lift
#print axioms free_iff_positive_test
#print axioms free_iff_test
end FastLaw.TM.LocalCut
