import Prune
namespace FastLaw.TM.Detect
open LocalCut FastLaw.Hom
variable {d a r : ℕ} {M N : Type} [Monoid M] [Monoid N]

/-- Two different delimiter choices determine even the length of the prefix. -/
theorem delimiter (u v x y : List Bool)
    (h : ∀ t : Bool, u ++ t::x = v ++ t::y) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      cases (h false).1.trans (h true).1.symm
  | cons b u ih =>
    cases v with
    | nil =>
      simp only [List.nil_append,List.cons_append,List.cons.injEq] at h
      cases (h false).1.symm.trans (h true).1
    | cons t v =>
      simp only [List.cons_append,List.cons.injEq] at h
      exact congrArg₂ List.cons (h true).1 (ih v (fun j => (h j).2))

def val (A : Fin a → M) (w : List (Fin a)) := (w.map A).prod

theorem subst_words (A : Fin a → M) (w : Bool → List (Fin a)) (u : List Bool) :
    val A (u.flatMap w) = (u.map (fun b => val A (w b))).prod := by
  induction u with
  | nil => simp [val]
  | cons b u ih =>
    simp only [val,List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]

def Factors (A : Fin a → M) (G : Fin a → N) : Prop :=
  ∀ u v, val A u = val A v → val G u = val G v

theorem pull_free (A : Fin a → M) (G : Fin a → N) (h : Factors A G)
    (free : WG.Public.Free G) : WG.Public.Free A := by
  obtain ⟨p,hp,fp⟩ := free
  choose w ne eq using fun b => LocalCut.word (hp b)
  refine ⟨fun b => val A (w b), ?_, ?_⟩
  · intro b
    exact shortMem' A _ (ne b)
  intro u v nu nv e
  have s := h (u.flatMap w) (v.flatMap w) (by rw [subst_words,subst_words]; exact e)
  have hpw : (fun b => val G (w b)) = p := funext eq
  rw [subst_words,subst_words,hpw] at s
  exact fp u v nu nv s
where
  shortMem' (D : Fin a → M) (w : List (Fin a)) (h : w ≠ []) :
      val D w ∈ Subsemigroup.closure (Set.range D) := by
    apply (WG.Public.generated D _).mp
    exact ⟨w,h,WG.Public.eval D w h⟩

variable {K : Type} [Semiring K]
abbrev Rect (K : Type) (p q : ℕ) := Matrix (Fin p) (Fin q) K

def localValue (A : Fin a → Rect K d d) (C : Rect K d r) (R : Rect K r d)
    (u : List (Fin a)) := R * val A u * C

def Observes (A : Fin a → Rect K d d) (C : Rect K d r) (R : Rect K r d)
    (G : Fin a → M) : Prop :=
  ∀ u v, val G u = val G v →
    localValue A C R u * localValue A C R v =
      localValue A C R v * localValue A C R u

theorem prefix_word (A : Fin a → Rect K d d) (C : Rect K d r) (R : Rect K r d)
    (i : Fin a) (fac : A i = C * R) (w : Bool → List (Fin a))
    (x : List (Fin a)) (u : List Bool) :
    localValue A C R (x ++ u.flatMap (fun b => i::w b)) =
      localValue A C R x * (u.map (fun b => localValue A C R (w b))).prod := by
  induction u generalizing x with
  | nil => simp
  | cons b u ih =>
    simp only [List.flatMap_cons,← List.append_assoc,ih,List.map_cons,List.prod_cons]
    simp [localValue,val,fac,Matrix.mul_assoc]

theorem push_free (A : Fin a → Rect K d d) (C : Rect K d r) (R : Rect K r d)
    (i : Fin a) (fac : A i = C * R) (G : Fin a → M) (obs : Observes A C R G)
    (w : Bool → List (Fin a))
    (inj : Function.Injective (fun u : List Bool =>
      (u.map (fun b => localValue A C R (w b))).prod)) : WG.Public.Free G := by
  let f := fun b => i::w b
  refine ⟨fun b => val G (f b),?_,?_⟩
  · intro b
    apply (WG.Public.generated G _).mp
    exact ⟨f b,by simp [f],WG.Public.eval _ _ (by simp [f])⟩
  intro u v _ _ e
  have eq : val G (u.flatMap f) = val G (v.flatMap f) := by
    rw [subst_words,subst_words]
    exact e
  apply delimiter u v v u
  intro t
  have ep : val G (w t ++ u.flatMap f) = val G (w t ++ v.flatMap f) := by
    simp only [val,List.map_append,List.prod_append] at eq ⊢
    rw [eq]
  have comm := obs _ _ ep
  unfold f at comm
  rw [prefix_word A C R i fac, prefix_word A C R i fac] at comm
  have id : (t::u) ++ (t::v) = (t::v) ++ (t::u) := inj (by
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons]
    exact comm)
  exact (List.cons.inj id).2

theorem decomposition (A : Fin a → Rect K d d) (B : Set (Fin a))
    (C : Fin a → Rect K d r) (R : Fin a → Rect K r d)
    (fac : ∀ i, i ∉ B → A i = C i * R i)
    {D : Fin a → Type} [∀ i, Monoid (D i)] (G : ∀ i, Fin a → D i)
    (factors : ∀ i, i ∉ B → Factors A (G i))
    (obs : ∀ i, i ∉ B → Observes A (C i) (R i) (G i)) :
    WG.Public.Free A ↔
      (∃ p, (∀ b : Bool, p b ∈ Subsemigroup.closure (A '' B)) ∧ FreePair p) ∨
      ∃ i, i ∉ B ∧ WG.Public.Free (G i) := by
  constructor
  · intro h
    rcases cut_strong A B C R fac h with keep|⟨i,hi,w,_,inj⟩
    · exact .inl keep
    exact .inr ⟨i,hi,push_free A _ _ i (fac i hi) _ (obs i hi) w inj⟩
  · rintro (h|⟨i,hi,h⟩)
    · exact retained_lift A B h
    exact pull_free A _ (factors i hi) h

#print axioms delimiter
#print axioms pull_free
#print axioms push_free
#print axioms decomposition
end FastLaw.TM.Detect
