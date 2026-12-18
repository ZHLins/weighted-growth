import MinorHeight
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
The fraction-free elimination state consists of the previous pivot and
a table indexed by the original row and column labels. Only entries still
needed by subsequent pivots are read. The identities also hold when a label
is repeated or when the final determinant vanishes.
-/

namespace FastLaw.Bareiss
open Matrix
variable {α : Type} {n m : ℕ} {R : Type} [CommRing R]

def block (A : α → α → R) (u : Fin n → α) (v : Fin m → α) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => A (u i) (v j)

def extend (u : Fin n → α) (x : α) : Fin (n+1) → α := Fin.snoc u x

def border (A : α → α → R) (f : Fin n → α) (x y : α) :=
  (block A (extend f x) (extend f y)).det

section Rational
variable (A : α → α → ℚ) (f : Fin n → α)

private noncomputable def correction [Invertible (block A f f)] (x y : α) : ℚ :=
  A x y - ∑ i, (∑ j, A x (f j) * (⅟(block A f f)) j i) * A (f i) y

private theorem schur [Invertible (block A f f)] (u v : Fin m → α) :
    (block A (Fin.append f u) (Fin.append f v)).det =
    (block A f f).det * (block (correction A f) u v).det := by
  let e := (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n+m))
  have eq : (block A (Fin.append f u) (Fin.append f v)).submatrix e e =
      fromBlocks (block A f f) (block A f v) (block A u f) (block A u v) := by
    ext i j
    cases i <;> cases j <;> simp [e,block]
  rw [← det_submatrix_equiv_self e,eq,det_fromBlocks₁₁]
  congr 2

private theorem one [Invertible (block A f f)] (x y : α) :
    border A f x y = (block A f f).det * correction A f x y := by
  have e := schur A f (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)
  rw [Fin.append_right_eq_snoc,Fin.append_right_eq_snoc,det_fin_one] at e
  exact e

private theorem two [Invertible (block A f f)] (p x y : α) :
    border A (extend f p) x y = (block A f f).det *
      (correction A f p p * correction A f x y - correction A f p y * correction A f x p) := by
  have e := schur A f (extend (fun _ : Fin 1 => p) x) (extend (fun _ : Fin 1 => p) y)
  unfold extend at e
  rw [Fin.append_snoc,Fin.append_snoc,Fin.append_right_eq_snoc,det_fin_two] at e
  simpa [border,extend,block,Fin.snoc] using e

private theorem rational_step (h : (block A f f).det ≠ 0) (p x y : α) :
    border A f p p * border A f x y - border A f x p * border A f p y =
      (block A f f).det * border A (extend f p) x y := by
  let _ := (block A f f).invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
  rw [two A f,one A f,one A f,one A f,one A f]
  ring
end Rational

variable (A : α → α → ℤ) (f : Fin n → α)

private theorem cast_block (g : Fin n → α) : ((block A f g).det : ℚ) =
    (block (fun i j => (A i j : ℚ)) f g).det := by
  rw [Int.cast_det]
  rfl

/-- The Desnanot–Jacobi identity on a nonzero common principal block. -/
theorem condensation (h : (block A f f).det ≠ 0) (p x y : α) :
    border A f p p * border A f x y - border A f x p * border A f p y =
      (block A f f).det * border A (extend f p) x y := by
  have hp : ((block A f f).det : ℚ) ≠ 0 := by exact_mod_cast h
  rw [cast_block] at hp
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_sub,Int.cast_mul,border,cast_block]
  exact rational_step _ _ hp p x y

structure State (α : Type) where
  divisor : ℤ
  entry : α → α → ℤ

def State.top (s : State α) (p x y : α) : ℤ :=
  s.entry p p * s.entry x y - s.entry x p * s.entry p y

def State.next (s : State α) (p : α) : State α :=
  ⟨s.entry p p,fun x y => s.top p x y / s.divisor⟩

/-- No determinant occurs in the recurrence. -/
def run : (n : ℕ) → (Fin n → α) → State α :=
  Nat.rec (motive := fun n => (Fin n → α) → State α)
    (fun _ => ⟨1,A⟩) (fun n prev f => (prev (Fin.init f)).next (f (Fin.last n)))

/-- Only proper leading blocks must be nonsingular. -/
def Good : (n : ℕ) → (Fin n → α) → Prop :=
  Nat.rec (motive := fun n => (Fin n → α) → Prop) (fun _ => True)
    (fun _ prev f => prev (Fin.init f) ∧ (block A (Fin.init f) (Fin.init f)).det ≠ 0)

theorem run_zero (g : Fin 0 → α) : run A 0 g = ⟨1,A⟩ := rfl

theorem run_succ (g : Fin (n+1) → α) :
    run A (n+1) g = (run A n (Fin.init g)).next (g (Fin.last n)) := rfl

theorem good_succ (g : Fin (n+1) → α) :
    Good A (n+1) g ↔ Good A n (Fin.init g) ∧ (block A (Fin.init g) (Fin.init g)).det ≠ 0 :=
  Iff.rfl

/-- All entries, including off-diagonal ones, are bordered minors. -/
theorem invariant (h : Good A n f) :
    run A n f = ⟨(block A f f).det,border A f⟩ := by
  induction n with
  | zero =>
    rw [run_zero,det_isEmpty]
    congr 1
    funext x y
    rw [border,det_fin_one]
    rfl
  | succ n ih =>
    rw [good_succ] at h
    rw [run_succ,ih _ h.1]
    have last : extend (Fin.init f) (f (Fin.last n)) = f := Fin.snoc_init_self f
    simp only [State.next,State.top]
    congr 1
    · rw [border,last]
    · funext x y
      rw [condensation A (Fin.init f) h.2,last,Int.mul_ediv_cancel_left _ h.2]

theorem exact_numerator (h : Good A n f) (hn : (block A f f).det ≠ 0) (p x y : α) :
    (run A n f).top p x y = (run A n f).divisor * border A (extend f p) x y := by
  rw [invariant A f h]
  exact condensation A f hn p x y

theorem exact_division (h : Good A n f) (hn : (block A f f).det ≠ 0) (p x y : α) :
    (run A n f).divisor ≠ 0 ∧
    (run A n f).divisor ∣ (run A n f).top p x y ∧
    ((run A n f).next p).entry x y = border A (extend f p) x y := by
  have nz : (run A n f).divisor ≠ 0 := by rw [invariant A f h]; exact hn
  refine ⟨nz,⟨_,exact_numerator A f h hn p x y⟩,?_⟩
  change (run A n f).top p x y / (run A n f).divisor = _
  rw [exact_numerator A f h hn,Int.mul_ediv_cancel_left _ nz]

theorem determinant (h : Good A n f) :
    (run A n f).divisor = (block A f f).det := by rw [invariant A f h]

theorem last_entry (g : Fin (n+1) → α) (h : Good A n (Fin.init g)) :
    (run A n (Fin.init g)).entry (g (Fin.last n)) (g (Fin.last n)) = (block A g g).det := by
  rw [invariant A _ h]
  change border A (Fin.init g) _ _ = _
  rw [border,extend,Fin.snoc_init_self]

#print axioms condensation
#print axioms invariant
#print axioms exact_numerator
#print axioms exact_division
#print axioms determinant
#print axioms last_entry
end FastLaw.Bareiss
