import ReachState

namespace FastLaw.Residue

variable {M : Type*} [Fintype M] [Monoid M] [DecidableEq M] {a : ℕ}

/-- A deterministic run cannot repeat a configuration up to and including
its first terminal configuration. This counts abstract stack instructions. -/
theorem step_time (A : Fin a → M) (e : Pairs M) (K : ℕ) (X : M) :
    ∃ n < 3*2^(stackBits a (Fintype.card M) K),
      (step A e K)^[n] (.run (.start X) []) = .ret (reach A K X) [] := by
  classical
  let f := step A e K
  let s : State a M := .run (.start X) []
  let z : State a M := .ret (reach A K X) []
  obtain ⟨halt,room⟩ := solve A e K X
  let n := Nat.find halt
  have hn : f^[n] s = z := Nat.find_spec halt
  let path (i : Fin (n+1)) : {s : State a M // Room K s} := ⟨f^[i.val] s,room i.val⟩
  have distinct (i j : Fin (n+1)) (h : i < j) (eq : path i = path j) : False := by
    have same : f^[i.val] s = f^[j.val] s := congrArg Subtype.val eq
    have early : f^[n-j.val+i.val] s = z := by
      rw [Function.iterate_add_apply,same,← Function.iterate_add_apply,
        Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt),hn]
    have bad : n ≤ n-j.val+i.val := Nat.find_min' halt early
    omega
  have inj : Function.Injective path := by
    intro i j h
    exact le_antisymm (le_of_not_gt (fun p => distinct j i p h.symm))
      (le_of_not_gt (fun p => distinct i j p h))
  let ix := (Fintype.equivFin M).symm
  have size := Fintype.card_le_of_injective _
    ((stateCode_injective ix a K).comp inj)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fun] at size
  exact ⟨n,size,hn⟩

/-- A closed finite iteration count, using stuttering at terminal states. -/
theorem step_cutoff (A : Fin a → M) (e : Pairs M) (K : ℕ) (X : M) :
    (step A e K)^[3*2^(stackBits a (Fintype.card M) K)] (.run (.start X) []) =
      .ret (reach A K X) [] := by
  obtain ⟨n,hi,h⟩ := step_time A e K X
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hi.le
  rw [hl,Nat.add_comm n,Function.iterate_add_apply,h]
  clear hl
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

#print axioms step_time
#print axioms step_cutoff

end FastLaw.Residue
