import WidthBarrier

namespace FastLaw.TM
open WG.Tape

def Caps (L : ℕ) (s : Store) : Prop := ∀ j, (s j).length ≤ L

/-- The same big steps as Runs, with a bound checked on every elementary
operation and with no running time limit. -/
inductive BRun (L : ℕ) : Op → Store → Store → Prop where
  | skip {s} : Caps L s → BRun L .skip s s
  | push {s i b} : Caps L s → Caps L (put s i (b::s i)) →
      BRun L (.push i b) s (put s i (b::s i))
  | pop {s i} : Caps L s → BRun L (.pop i) s (put s i (s i).tail)
  | seq {x y s t u} : BRun L x s t → BRun L y t u → BRun L (.seq x y) s u
  | yes {i x y s t} : top s i = true → BRun L x s t → BRun L (.cond i x y) s t
  | no {i x y s t} : top s i = false → BRun L y s t → BRun L (.cond i x y) s t
  | stop {i x s} : top s i = false → Caps L s → BRun L (.loop i x) s s
  | more {i x s t u} : top s i = true → BRun L x s t → BRun L (.loop i x) t u →
      BRun L (.loop i x) s u

variable {L K : ℕ} {p : Op} {s t : Store} {n : ℕ}

theorem Caps.mono (h : Caps L s) (e : L ≤ K) : Caps K s := fun j => (h j).trans e

theorem Caps.init {x : List Bool} (h : x.length ≤ L) : Caps L (init x) := by
  intro i
  by_cases hi : i = 0 <;> simp [WG.Tape.init,put,hi,h]

theorem BRun.src (h : BRun L p s t) : Caps L s := by
  induction h <;> assumption

theorem BRun.dst (h : BRun L p s t) : Caps L t := by
  induction h with
  | @pop s i a =>
    intro j
    have := a j
    by_cases e : j=i <;> simp [put,e] at * <;> omega
  | _ => assumption

theorem BRun.mono (h : BRun L p s t) (e : L ≤ K) : BRun K p s t := by
  induction h with
  | skip a => exact .skip (a.mono e)
  | push a b => exact .push (a.mono e) (b.mono e)
  | pop a => exact .pop (a.mono e)
  | seq _ _ u v => exact .seq u v
  | yes b _ u => exact .yes b u
  | no b _ u => exact .no b u
  | stop b a => exact .stop b (a.mono e)
  | more b _ _ u v => exact .more b u v

theorem BRun.runs (h : BRun L p s t) : ∃ n, Runs p s t n := by
  induction h with
  | skip => exact ⟨_,.skip _⟩
  | push => exact ⟨_,.push _ _ _⟩
  | pop => exact ⟨_,.pop _ _⟩
  | seq _ _ u v =>
    obtain ⟨_,a⟩ := u
    obtain ⟨_,b⟩ := v
    exact ⟨_,.seq a b⟩
  | yes b _ u =>
    obtain ⟨_,a⟩ := u
    exact ⟨_,.yes b a⟩
  | no b _ u =>
    obtain ⟨_,a⟩ := u
    exact ⟨_,.no b a⟩
  | stop b => exact ⟨_,.stop b⟩
  | more b _ _ u v =>
    obtain ⟨_,a⟩ := u
    obtain ⟨_,c⟩ := v
    exact ⟨_,.more b a c⟩

theorem BRun.of_runs (r : Runs p s t n) (h : ∀ j, (s j).length+n ≤ L) : BRun L p s t := by
  induction r with
  | skip => exact .skip (fun j => (Nat.le_add_right _ _).trans (h j))
  | push s i b =>
    exact .push (fun j => (Nat.le_add_right _ _).trans (h j))
      (fun j => (cells (.push s i b) j).trans (h j))
  | pop => exact .pop (fun j => (Nat.le_add_right _ _).trans (h j))
  | seq a _ u v =>
    exact .seq (u (fun j => by specialize h j; omega))
      (v (fun j => by specialize h j; have := cells a j; omega))
  | yes b _ u => exact .yes b (u (fun j => by specialize h j; omega))
  | no b _ u => exact .no b (u (fun j => by specialize h j; omega))
  | stop b => exact .stop b (fun j => (Nat.le_add_right _ _).trans (h j))
  | more b a _ u v =>
    exact .more b (u (fun j => by specialize h j; omega))
      (v (fun j => by specialize h j; have := cells a j; omega))
  | le _ _ u => exact u (fun j => by specialize h j; omega)

#print axioms Caps.init
#print axioms BRun.src
#print axioms BRun.dst
#print axioms BRun.of_runs
#print axioms BRun.mono
#print axioms BRun.runs
end FastLaw.TM
