import BareissGram

/-!
A materialized form of fraction-free elimination. Every old table is read
through vector lookups. The counter charges one update per newly written
cell after initialization, including those already outside the trailing
block. It is not a count of bit operations.
-/
namespace FastLaw.Bareiss

variable {α : Type} {k n d : ℕ}

abbrev Grid (n : ℕ) := Vector (Vector ℤ n) n

def grid (f : Fin n → Fin n → ℤ) : Grid n :=
  Vector.ofFn fun i => Vector.ofFn fun j => f i j

def cells (t : Grid n) : ℕ := (t.toList.map fun r => r.toList.length).sum

theorem cells_eq (t : Grid n) : cells t = n^2 := by
  simp [cells,sq]

structure Table (n : ℕ) where
  divisor : ℤ
  data : Grid n
  updates : ℕ

def Table.view (t : Table n) : State (Fin n) :=
  ⟨t.divisor,fun i j => t.data[i.val][j.val]⟩

def Table.answer (t : Table (k+1)) : ℤ := t.data[k][k]

def Table.advance (t : Table n) (p : Fin n) : Table n :=
  let u := t.view.next p
  let values := grid u.entry
  ⟨u.divisor,values,t.updates + cells values⟩

theorem Table.advance_view (t : Table n) (p : Fin n) :
    (t.advance p).view = t.view.next p := by
  simp [advance,view,grid]

theorem Table.advance_charge (t : Table n) (p : Fin n) :
    (t.advance p).updates = t.updates + n^2 := by simp [advance,cells_eq]

def State.sample (s : State α) (F : Fin n → α) : State (Fin n) :=
  ⟨s.divisor,fun i j => s.entry (F i) (F j)⟩

/-- F lists every label of interest, including the candidate. The pivot
sequence consists of positions in that fixed list. -/
def stages (A : α → α → ℤ) (F : Fin n → α) : (r : ℕ) → (Fin r → Fin n) → Table n :=
  Nat.rec (motive := fun r => (Fin r → Fin n) → Table n)
    (fun _ => ⟨1,grid (fun i j => A (F i) (F j)),0⟩)
    (fun r prev p => (prev (Fin.init p)).advance (p (Fin.last r)))

theorem stages_correct (A : α → α → ℤ) (F : Fin n → α) (p : Fin k → Fin n) :
    (stages A F k p).view = (run A k (F ∘ p)).sample F ∧
      (stages A F k p).updates = k*n^2 := by
  induction k with
  | zero =>
    rw [run_zero]
    simp [stages,State.sample,Table.view,grid]
  | succ k ih =>
    obtain ⟨v,c⟩ := ih (Fin.init p)
    have eq : stages A F (k+1) p =
        (stages A F k (Fin.init p)).advance (p (Fin.last k)) := rfl
    rw [eq,Table.advance_view,Table.advance_charge,v,c,run_succ,Nat.succ_mul]
    exact ⟨rfl,rfl⟩

def table (A : α → α → ℤ) (f : Fin k → α) (x : α) : Table (k+1) :=
  stages A (extend f x) k Fin.castSucc

theorem table_correct (A : α → α → ℤ) (f : Fin k → α) (x : α) :
    let t := table A f x
    t.answer = (run A k f).entry x x ∧ t.updates = k*(k+1)^2 := by
  obtain ⟨h,u⟩ := stages_correct A (extend f x) (Fin.castSucc : Fin k → Fin (k+1))
  have eq : extend f x ∘ Fin.castSucc = f := by funext i; simp [extend]
  rw [eq] at h
  refine ⟨?_,u⟩
  change (stages A (extend f x) k Fin.castSucc).view.entry (Fin.last k) (Fin.last k) = _
  rw [h]
  simp [State.sample,extend]

theorem table_verdict (m : ℕ) (f : Fin k → Matrix (Fin d) (Fin d) ℤ)
    (x : Matrix (Fin d) (Fin d) ℤ)
    (h : LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
      ((t : Multiset (Fin d × Fin d)).map (fun p => (f i p.1 p.2 : ℚ))).prod)) :
    (table (fun u v => gramEntry u v m) f x).answer ≠ 0 ↔
      LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
        ((t : Multiset (Fin d × Fin d)).map (fun p =>
          ((Fin.cons x f : Fin (k+1) → Matrix (Fin d) (Fin d) ℤ) i p.1 p.2 : ℚ))).prod) := by
  rw [(table_correct _ f x).1]
  exact gram_verdict m f x h

#print axioms cells_eq
#print axioms Table.advance_view
#print axioms Table.advance_charge
#print axioms stages_correct
#print axioms table_correct
#print axioms table_verdict
end FastLaw.Bareiss
