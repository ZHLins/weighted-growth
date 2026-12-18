import FastC

namespace FastLaw.Hom
open Module

def bound (d L : ℕ) := (d*d + L - 1).choose L

abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K
abbrev Slot (d : ℕ) := Fin d × Fin d

variable {K : Type} [Field K] {d s L n m : ℕ}

def coord (X : Mat K d) : Slot d → K
  | (i,j) => X i j

def mono (t : Sym (Slot d) n) (X : Mat K d) : K :=
  ((t : Multiset (Slot d)).map (coord X)).prod

def space (K : Type) [Field K] (d n : ℕ) : Submodule K (Mat K d → K) :=
  Submodule.span K (Set.range (mono (K := K) (d := d) (n := n)))

theorem finite (K : Type) [Field K] (d n : ℕ) : FiniteDimensional K (space K d n) := by
  classical
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

theorem size (K : Type) [Field K] (d n : ℕ) : finrank K (space K d n) ≤ bound d n := by
  classical
  let f := mono (K := K) (d := d) (n := n)
  have c : Fintype.card (Sym (Slot d) n) = bound d n := by
    rw [Sym.card_sym_eq_choose,Fintype.card_prod,Fintype.card_fin]
    unfold bound
    congr 1
  rw [← c]
  apply (finrank_span_le_card (R := K) (Set.range f)).trans
  rw [Set.toFinset_card]
  exact Fintype.card_range_le f

theorem monomial (t : Sym (Slot d) n) : mono t ∈ space K d n :=
  Submodule.subset_span (Set.mem_range_self _)

theorem constant (a : K) : (fun _ : Mat K d => a) ∈ space K d 0 := by
  have eq : (fun _ : Mat K d => a) = a • mono (Sym.nil : Sym (Slot d) 0) := by
    funext X
    simp [mono]
  rw [eq]
  exact (space K d 0).smul_mem _ (monomial _)

theorem entry (i j : Fin d) : (fun X : Mat K d => X i j) ∈ space K d 1 := by
  have eq : (fun X : Mat K d => X i j) = mono (Sym.replicate 1 (i,j)) := by
    funext X
    simp [mono,coord,Sym.coe_replicate]
  exact eq ▸ monomial _

theorem multiply {f g : Mat K d → K} (hf : f ∈ space K d n) (hg : g ∈ space K d m) :
    (fun X => f X * g X) ∈ space K d (n+m) := by
  change f * g ∈ space K d (n+m)
  induction hf using Submodule.span_induction with
  | zero => simp
  | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul a x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | mem x hx =>
    obtain ⟨p,rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul a x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h
    | mem y hy =>
      obtain ⟨q,rfl⟩ := hy
      have eq : mono p * mono q = (mono (p.append q) : Mat K d → K) := by
        funext X
        simp [mono,Multiset.prod_add]
      rw [eq]
      exact monomial _

theorem matrixMul {f g : Mat K d → Mat K d}
    (hf : ∀ i j, (fun X => f X i j) ∈ space K d n)
    (hg : ∀ i j, (fun X => g X i j) ∈ space K d m) :
    ∀ i j, (fun X => (f X * g X) i j) ∈ space K d (n+m) := by
  intro i j
  have h := (space K d (n+m)).sum_mem
    (t := Finset.univ) (fun k _ => multiply (hf i k) (hg k j))
  have eq : (fun X => (f X * g X) i j) = ∑ k, fun X => f X i k * g X k j := by
    funext X
    rw [Matrix.mul_apply, Finset.sum_apply]
  exact eq ▸ h

theorem coordShift (B : Mat K d) (i : Slot d) :
    (fun X => coord (X*B) i) ∈ space K d 1 := by
  obtain ⟨a,b⟩ := i
  exact matrixMul (n := 1) (m := 0) (f := id) (g := fun _ => B)
    entry (fun _ _ => constant _) a b

theorem shift (B : Mat K d) {f : Mat K d → K} (hf : f ∈ space K d n) :
    (fun X => f (X*B)) ∈ space K d n := by
  induction hf using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul a x _ h => exact Submodule.smul_mem _ a h
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    have h : ∀ p : Multiset (Slot d), (fun X => (p.map (coord (X*B))).prod) ∈ space K d p.card := by
      intro p
      induction p using Multiset.induction_on with
      | empty => simp only [Multiset.map_zero, Multiset.prod_zero]; exact constant _
      | cons a p ih =>
        simp only [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
        rw [Nat.add_comm p.card]
        exact multiply (coordShift B a) ih
    simpa only [Sym.card_coe, mono] using h (t : Multiset (Slot d))

def sample (L : ℕ) (X : Mat K d) : Module.Dual K (space K d L) where
  toFun f := f.val X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (L : ℕ) (B : Mat K d) : Module.End K (space K d L) where
  toFun f := ⟨fun X => f.val (X*B),shift B f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullSample (L : ℕ) (B X : Mat K d) :
    (pull L B).dualMap (sample L X) = sample L (X*B) := rfl

variable (A : Fin s → Mat K d)

def short (A : Fin s → Mat K d) (n : ℕ) : Set (Mat K d) :=
  {X | ∃ w : List (Fin s), w ≠ [] ∧ w.length ≤ n ∧ (w.map A).prod = X}

theorem propagate (W : Submodule K (Module.Dual K (space K d L)))
    (start : ∀ i, sample L (A i) ∈ W)
    (step : ∀ i F, F ∈ W → (pull L (A i)).dualMap F ∈ W) :
    ∀ X ∈ Subsemigroup.closure (Set.range A), sample L X ∈ W := by
  have stronger : ∀ X ∈ Subsemigroup.closure (Set.range A),
      sample L X ∈ W ∧ ∀ F ∈ W, (pull L X).dualMap F ∈ W := by
    intro X hx
    induction hx using Subsemigroup.closure_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨start i,step i⟩
    | mul x y _ _ hx hy =>
      refine ⟨hy.2 _ hx.1,?_⟩
      intro F hF
      have comp : pull L (x*y) = (pull L x).comp (pull L y) := by
        apply LinearMap.ext
        intro f
        apply Subtype.ext
        funext z
        change f.val (z*(x*y)) = f.val ((z*x)*y)
        rw [mul_assoc]
      rw [comp]
      exact hy.2 _ (hx.2 _ hF)
  exact fun X hx => (stronger _ hx).1

def Covers (A : Fin s → Mat K d) (L : ℕ) (B : Set (Mat K d)) : Prop :=
  ∀ X ∈ Subsemigroup.closure (Set.range A),
    sample L X ∈ Submodule.span K (sample L '' B)

theorem coverByExtension (A : Fin s → Mat K d) (B : Set (Mat K d))
    (start : ∀ i, sample L (A i) ∈ Submodule.span K (sample L '' B))
    (step : ∀ i X, X ∈ B → sample L (X * A i) ∈ Submodule.span K (sample L '' B)) :
    Covers A L B := by
  apply propagate A _ start
  intro i F hF
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨X,hX,rfl⟩ := h
    exact step i X hX
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem shortMem (A : Fin s → Mat K d) (n : ℕ) :
    short A n ⊆ Subsemigroup.closure (Set.range A) := by
  rintro _ ⟨w,nw,len,rfl⟩
  clear len
  induction w with
  | nil => contradiction
  | cons i w ih =>
    have h : A i ∈ Subsemigroup.closure (Set.range A) :=
      Subsemigroup.subset_closure (Set.mem_range_self i)
    by_cases hw : w = []
    · simpa [hw] using h
    exact Subsemigroup.mul_mem _ h (ih hw)

#print axioms size
#print axioms multiply
#print axioms shift
#print axioms propagate
#print axioms coverByExtension
end FastLaw.Hom
