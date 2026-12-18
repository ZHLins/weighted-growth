import PolySpace

namespace FastLaw.TM.LocalCut
variable {K : Type} [Semiring K] {d a r : ℕ}

def FreePair {M : Type} [Monoid M] (p : Bool → M) : Prop :=
  ∀ u v : List Bool, u ≠ [] → v ≠ [] → (u.map p).prod = (v.map p).prod → u = v

/-- A copy of the distinguished letter on either side of every gap. -/
noncomputable def interleave (t : Bool) : List Bool → List Bool
  | [] => [t]
  | b :: w => t :: b :: interleave t w

theorem interleave_ne (t : Bool) (w : List Bool) : interleave t w ≠ [] := by
  cases w <;> simp [interleave]

theorem interleave_injective (t : Bool) : Function.Injective (interleave t) := by
  intro u
  induction u with
  | nil => intro v h; cases v <;> simp [interleave] at *
  | cons b u ih =>
    rintro (_|⟨c,v⟩) h
    · simp [interleave] at h
    simp only [interleave,List.cons.injEq,true_and] at h
    exact congrArg₂ List.cons h.1 (ih h.2)

/-- Rectangular factorization of one member of a free pair. Sandwiching
its two original letters gives an injective evaluation on all words,
including the empty word. No cancellation of a singular matrix is used. -/
theorem compress (p : Bool → Matrix (Fin d) (Fin d) K) (hp : FreePair p)
    (t : Bool) (X : Matrix (Fin d) (Fin r) K) (Y : Matrix (Fin r) (Fin d) K)
    (ht : p t = X * Y) :
    Function.Injective (fun u : List Bool => (u.map (fun b => Y * p b * X)).prod) := by
  have eq (u : List Bool) : ((interleave t u).map p).prod =
      X * (u.map (fun b => Y * p b * X)).prod * Y := by
    induction u with
    | nil => simp [interleave,ht]
    | cons b u ih =>
      simp only [interleave,List.map_cons,List.prod_cons,ih,ht,Matrix.mul_assoc]
  intro u v h
  apply interleave_injective t
  apply hp _ _ (interleave_ne t u) (interleave_ne t v)
  rw [eq,eq]
  exact congrArg (fun Z => X * Z * Y) h

theorem word {M : Type} [Monoid M] {A : Fin a → M} {x : M}
    (h : x ∈ Subsemigroup.closure (Set.range A)) :
    ∃ w : List (Fin a), w ≠ [] ∧ (w.map A).prod = x := by
  obtain ⟨w,hw,e⟩ := (WG.Public.generated A x).mpr h
  rw [WG.Public.eval A w hw] at e
  exact ⟨w,hw,Option.some.inj e⟩

theorem retained {M : Type} [Monoid M] {A : Fin a → M} {B : Set (Fin a)}
    {w : List (Fin a)} (ne : w ≠ []) (keep : ∀ i ∈ w, i ∈ B) :
    (w.map A).prod ∈ Subsemigroup.closure (A '' B) := by
  induction w with
  | nil => contradiction
  | cons i w ih =>
    have hi : A i ∈ Subsemigroup.closure (A '' B) :=
      Subsemigroup.subset_closure ⟨i,keep i (by simp),rfl⟩
    by_cases hw : w = []
    · simpa [hw] using hi
    exact Subsemigroup.mul_mem _ hi (ih hw (fun j h => keep j (List.mem_cons_of_mem _ h)))

/-- Either the retained generators already contain a free pair, or
a single discarded generator detects a free pair in the smaller size.
The intermediate words can even be taken nonempty. -/
theorem cut_strong (A : Fin a → Matrix (Fin d) (Fin d) K) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) K) (R : Fin a → Matrix (Fin r) (Fin d) K)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (h : WG.Public.Free A) :
    (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
      ∃ i, i ∉ B ∧ ∃ w : Bool → List (Fin a), (∀ b, w b ≠ []) ∧
        Function.Injective (fun u : List Bool =>
          (u.map (fun b => R i * ((w b).map A).prod * C i)).prod) := by
  obtain ⟨p,hp,free⟩ := h
  choose f ne eq using fun b => word (hp b)
  by_cases keep : ∀ b i, i ∈ f b → i ∈ B
  · exact Or.inl ⟨p,fun b => eq b ▸ retained (A:=A) (ne b) (keep b),free⟩
  push Not at keep
  obtain ⟨t,i,hi,out⟩ := keep
  obtain ⟨l,v,e⟩ := List.append_of_mem hi
  let X := (l.map A).prod * C i
  let Y := R i * (v.map A).prod
  have ht : p t = X * Y := by
    rw [← eq t,e]
    simp only [X,Y,List.map_append,List.prod_append,List.map_cons,List.prod_cons,fac i out,
      Matrix.mul_assoc]
  let w := fun b => v ++ f b ++ l
  have same : (fun b => R i * ((w b).map A).prod * C i) = (fun b => Y * p b * X) := by
    funext b
    simp only [X,Y,w,List.map_append,List.prod_append,eq,Matrix.mul_assoc]
  refine Or.inr ⟨i,out,w,fun b => by simp [w,ne b],?_⟩
  rw [same]
  exact compress p free t X Y ht

theorem cut (A : Fin a → Matrix (Fin d) (Fin d) K) (B : Set (Fin a))
    (C : Fin a → Matrix (Fin d) (Fin r) K) (R : Fin a → Matrix (Fin r) (Fin d) K)
    (fac : ∀ i, i ∉ B → A i = C i * R i) (h : WG.Public.Free A) :
    (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
      ∃ i, i ∉ B ∧ ∃ w : Bool → List (Fin a),
        FreePair (fun b => R i * ((w b).map A).prod * C i) := by
  rcases cut_strong A B C R fac h with h|⟨i,out,w,_,inj⟩
  · exact Or.inl h
  exact Or.inr ⟨i,out,w,fun _ _ _ _ e => inj e⟩

#print axioms interleave_injective
#print axioms compress
#print axioms word
#print axioms retained
#print axioms cut_strong
#print axioms cut
end FastLaw.TM.LocalCut
