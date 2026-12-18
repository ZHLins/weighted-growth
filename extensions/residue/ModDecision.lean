import ModTest

namespace FastLaw.Residue
open TM Hom

/-- A scan with one counter. At exhaustion the state stutters. -/
def tick {n : ℕ} (f : Fin n → Bool) (s : Fin (n+1) × Bool) : Fin (n+1) × Bool :=
  if h : s.1.val < n then (⟨s.1.val+1,Nat.succ_lt_succ h⟩,s.2 || f ⟨s.1,h⟩) else s

def scan {n : ℕ} (f : Fin n → Bool) : Bool := ((tick f)^[n] (0,false)).2

theorem scan_iff {n : ℕ} (f : Fin n → Bool) :
    scan f = true ↔ ∃ j, f j = true := by
  have spec (k : ℕ) (h : k ≤ n) : let z := (tick f)^[k] (0,false)
      z.1.val = k ∧ (z.2 = true ↔ ∃ j, j.val < k ∧ f j = true) := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨val,ok⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      let z := (tick f)^[k] (0,false)
      change z.1.val = k at val
      change z.2 = true ↔ _ at ok
      have lt : z.1.val < n := val.trans_lt h
      change (tick f z).1.val = _ ∧ ((tick f z).2 = true ↔ _)
      simp only [tick,dite_eq_left lt,Bool.or_eq_true]
      refine ⟨congrArg Nat.succ val,?_⟩
      rw [ok]
      constructor
      · rintro (⟨j,l,e⟩|e)
        · exact ⟨j,Nat.lt_succ_of_lt l,e⟩
        exact ⟨⟨z.1.val,lt⟩,by dsimp; omega,e⟩
      · rintro ⟨j,l,e⟩
        by_cases m : j.val < k
        · exact Or.inl ⟨j,m,e⟩
        exact Or.inr (by convert e using 2; apply Fin.ext; dsimp; omega)
  exact (spec n le_rfl).2.trans ⟨fun ⟨j,_,e⟩ => ⟨j,e⟩,fun ⟨j,e⟩ => ⟨j,j.isLt,e⟩⟩

variable {m : ℕ} [NeZero m]
def arrived (i : Case) (X : Mat (ZMod m) i.d) : Bool :=
  match walk i m X (walkLimit i) with
  | .ret b [] => b
  | _ => false

theorem arrived_iff (i : Case) (X : Mat (ZMod m) i.d) :
    arrived i X = true ↔ walk i m X (walkLimit i) = .ret true [] := by
  unfold arrived
  generalize walk i m X (walkLimit i) = w
  cases w with
  | run => simp
  | ret b t => cases t <;> simp

def inspectPair (i : Case) (X Y : Mat (ZMod m) i.d) : Bool :=
  arrived i X && arrived i Y && decide ((compact X Y).1 ≠ (compact X Y).2)

def testMod (i : Case) (m : ℕ) [NeZero m] : Bool :=
  scan (fun x => scan (fun y =>
    inspectPair i ((radix i.d m).symm x) ((radix i.d m).symm y)))

theorem testMod_iff (i : Case) : testMod i m = true ↔ At i m := by
  simp only [testMod,scan_iff,inspectPair,Bool.and_eq_true,arrived_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨x,y,⟨a,b⟩,c⟩
    exact ⟨_,_,a,b,c⟩
  · rintro ⟨X,Y,a,b,c⟩
    refine ⟨radix i.d m X,radix i.d m Y,?_⟩
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact ⟨⟨a,b⟩,c⟩

def verdict (i : Case) : Bool :=
  !(scan (fun j : Fin (limit i - 1) => testMod i (j.val+2)))

theorem verdict_false (i : Case) : verdict i = false ↔ Hit i := by
  simp only [verdict,Bool.not_eq_false',scan_iff,testMod_iff]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨j.val+2,by omega,by omega,h⟩
  · rintro ⟨n,l,h,q⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' l
    exact ⟨⟨k,by omega⟩,q⟩

theorem decision (i : Case) :
    (verdict i = true ↔ WG.Journal.Subexp i.A) ∧
    (verdict i = false ↔ WG.Public.Free i.A) ∧
    verdict i = Hom.answer i.A := by
  have yes : verdict i = true ↔ WG.Journal.Subexp i.A := by
    rw [← no_hit, ← verdict_false,Bool.not_eq_false]
  exact ⟨yes,(verdict_false i).trans (hit_iff i),
    Bool.eq_iff_iff.mpr (yes.trans (TM.Task.journal i).symm)⟩

#print axioms scan_iff
#print axioms arrived_iff
#print axioms testMod_iff
#print axioms verdict_false
#print axioms decision
end FastLaw.Residue
