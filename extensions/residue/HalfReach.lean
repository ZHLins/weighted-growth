import MachineTime

namespace FastLaw.Residue

/-- Bits for one target, a pair index, a generator index and four control states. -/
def frameBits (a N : ℕ) := 3*N.size + a.size + 2

/-- k+1 frame slots plus a cursor in the range 0 through k. -/
def stackBits (a N k : ℕ) := (k+1)*frameBits a N + k.size

variable {M : Type*} [Monoid M] [Fintype M] [DecidableEq M] {a : ℕ}

/-- Products of positive length at most 2^k. The two subqueries use the
same preceding level. No empty product is included at level zero. -/
def reach (A : Fin a → M) (k : ℕ) : M → Bool :=
  Nat.rec (motive := fun _ => M → Bool)
    (fun X => decide (∃ j, A j = X))
    (fun _ prev X => prev X || decide (∃ U V, U * V = X ∧ prev U = true ∧ prev V = true)) k

theorem reach_zero (A : Fin a → M) (X : M) :
    reach A 0 X = true ↔ ∃ j, A j = X :=
  decide_eq_true_iff

theorem reach_succ (A : Fin a → M) (k : ℕ) (X : M) :
    reach A (k+1) X = true ↔ reach A k X = true ∨
      ∃ U V, U * V = X ∧ reach A k U = true ∧ reach A k V = true := by
  change (reach A k X || decide (∃ U V, U * V = X ∧ reach A k U = true ∧
    reach A k V = true)) = true ↔ _
  rw [Bool.or_eq_true,decide_eq_true_iff]

theorem reach_iff (A : Fin a → M) (k : ℕ) (X : M) :
    reach A k X = true ↔
      ∃ u : List (Fin a), u ≠ [] ∧ u.length ≤ 2^k ∧ (u.map A).prod = X := by
  induction k generalizing X with
  | zero =>
    rw [reach_zero,pow_zero]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨[j],List.cons_ne_nil _ _,le_rfl,by simp⟩
    · rintro ⟨_ | ⟨j,u⟩,h,l,e⟩
      · exact False.elim (h rfl)
      · have hu : u = [] := by simpa using l
        subst u
        exact ⟨j,by simpa using e⟩
  | succ k ih =>
    rw [reach_succ,pow_succ]
    constructor
    · rintro (h | ⟨U,V,e,p,q⟩)
      · obtain ⟨u,hu,l,eq⟩ := (ih X).mp h
        exact ⟨u,hu,by omega,eq⟩
      · obtain ⟨u,hu,l,eu⟩ := (ih U).mp p
        obtain ⟨v,_,m,ev⟩ := (ih V).mp q
        refine ⟨u++v,by simp [hu],?_,?_⟩
        · rw [List.length_append]; omega
        · rw [List.map_append,List.prod_append,eu,ev,e]
    · rintro ⟨u,hu,l,e⟩
      by_cases h : u.length ≤ 2^k
      · exact Or.inl ((ih X).mpr ⟨u,hu,h,e⟩)
      have pos : 0 < 2^k := pow_pos (by decide) _
      have lt : 2^k ≤ u.length := by omega
      refine Or.inr ⟨((u.take (2^k)).map A).prod,((u.drop (2^k)).map A).prod,?_,
        (ih _).mpr ⟨u.take (2^k),?_,?_,rfl⟩,(ih _).mpr ⟨u.drop (2^k),?_,?_,rfl⟩⟩
      · rw [← List.prod_append,← List.map_append,List.take_append_drop,e]
      · intro eq
        have z := congrArg List.length eq
        rw [List.length_take,List.length_nil,min_eq_left lt] at z
        exact pos.ne' z
      · rw [List.length_take]; exact min_le_left _ _
      · intro eq
        have z := congrArg List.length eq
        rw [List.length_drop,List.length_nil] at z
        omega
      · rw [List.length_drop]; omega

#print axioms reach_zero
#print axioms reach_succ
#print axioms reach_iff

end FastLaw.Residue
