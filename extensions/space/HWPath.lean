import HWRun

namespace FastLaw.TM.Motion
open WG.Tape WG.Multi

variable {N k L : ℕ} {M : Table N k} {u v w : Config N k} {s t z : Store}

def delta : Dir → ℤ
  | none => 0
  | some false => -1
  | some true => 1

def shift (M : Table N k) (u : Config N k) (j : Fin k) : ℤ :=
  delta ((M u.pc (fun l => scanned (u.tapes l))).2 j).2

/-- Physical coordinate of tape j's head at time n, with origin at its
initial location and positive offset to the right. Includes all moves. -/
def head (M : Table N k) (u : Config N k) (j : Fin k) : ℕ → ℤ
  | 0 => 0
  | n+1 => shift M u j + head M (WG.Multi.next M u) j n

theorem shift_unit (M : Table N k) (u : Config N k) (j : Fin k) :
    -1 ≤ shift M u j ∧ shift M u j ≤ 1 := by
  unfold shift
  generalize ((M u.pc _).2 j).2 = d
  rcases d with _|(_|_) <;> decide

theorem head_add (M : Table N k) (u : Config N k) (j : Fin k) (a b : ℕ) :
    head M u j (a+b) = head M u j a + head M (run M a u) j b := by
  induction a generalizing u with
  | zero => simp only [head,zero_add,run]
  | succ a ih => rw [Nat.succ_add,head,ih,head,run,add_assoc]

theorem head_time (M : Table N k) (u : Config N k) (j : Fin k) (n : ℕ) :
    -(n:ℤ) ≤ head M u j n ∧ head M u j n ≤ (n:ℤ) := by
  induction n generalizing u with
  | zero => simp only [head,Nat.cast_zero,neg_zero,le_refl,and_self]
  | succ n ih =>
    specialize ih (WG.Multi.next M u)
    have := shift_unit M u j
    rw [head]
    omega

/-- A stack deck is aligned at its rightmost end. Position zero is
the position of the empty deck. -/
def location (s : Store) (j : Fin k) : ℤ := -((s j.val).length : ℤ)

def Inside (L : ℕ) (a : ℤ) : Prop := -(L:ℤ) ≤ a ∧ a ≤ 0

theorem at_deck (b : Caps L s) (j : Fin k) : Inside L (location s j) := by
  unfold Inside location
  have := b j.val
  omega

/-- Traversal of a block between two stack boundaries. The head range
is checked for every prefix, including intermediate writes. -/
def Route (L : ℕ) (M : Table N k) (u v : Config N k) (s t : Store) : Prop :=
  ∃ n, run M n u = v ∧
    (∀ j, location s j + head M u j n = location t j) ∧
    ∀ j a, a ≤ n → Inside L (location s j + head M u j a)

theorem Route.trans (a : Route L M u v s t) (b : Route L M v w t z) :
    Route L M u w s z := by
  obtain ⟨n,h,g,q⟩ := a
  obtain ⟨m,h',g',q'⟩ := b
  refine ⟨n+m,by rw [run_add,h,h'],fun j => ?_,fun j i le => ?_⟩
  · rw [head_add,h,← add_assoc,g,g']
  by_cases d : i ≤ n
  · exact q _ _ d
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge d)
  rw [head_add,h,← add_assoc,g]
  exact q' _ _ (by omega)

theorem Route.one (b : Caps L s) (c : Caps L t)
    (f : WG.Multi.next M u = v)
    (g : ∀ j, location s j + shift M u j = location t j) :
    Route L M u v s t := by
  refine ⟨1,f,fun j => ?_,fun j i le => ?_⟩
  · simp only [head,add_zero,g]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simpa only [head,add_zero] using at_deck b j
  simp only [head,add_zero,g]
  exact at_deck c j

theorem Route.still (b : Caps L s)
    (f : WG.Multi.next M u = v) (g : ∀ j, shift M u j = 0) :
    Route L M u v s s :=
  Route.one b b f (fun j => by rw [g,add_zero])

#print axioms head_add
#print axioms head_time
#print axioms Route.one
#print axioms Route.trans
end FastLaw.TM.Motion
