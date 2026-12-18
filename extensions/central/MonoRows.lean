import Prune

namespace FastLaw.TM.MonoRows
open FastLaw.Hom FastLaw.TM.LocalCut
variable {n : ℕ}

def Sparse (X : Mat ℚ n) : Prop :=
  ∀ i j k, X i j ≠ 0 → X i k ≠ 0 → j = k

abbrev State (n : ℕ) := Fin n → Fin n

def Follows (X : Mat ℚ n) (f : State n) : Prop :=
  ∀ i j, j ≠ f i → X i j = 0

theorem Sparse.realize {X : Mat ℚ n} (h : Sparse X) : ∃ f, Follows X f := by
  have ex (i : Fin n) : ∃ k, ∀ j, j ≠ k → X i j = 0 := by
    by_cases nz : ∃ k, X i k ≠ 0
    · obtain ⟨k,hk⟩ := nz
      exact ⟨k,fun j hne => Classical.byContradiction fun hj => hne (h i j k hj hk)⟩
    push Not at nz
    exact ⟨i,fun j _ => nz j⟩
  choose f hf using ex
  exact ⟨f,hf⟩

theorem Follows.entry {X : Mat ℚ n} {f : State n} (h : Follows X f)
    (Y : Mat ℚ n) (i j : Fin n) : (X * Y) i j = X i (f i) * Y (f i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f i)]
  · intro k _ hne
    rw [h i k hne,zero_mul]
  · simp

theorem Follows.mul {X Y : Mat ℚ n} {f g : State n}
    (h : Follows X f) (k : Follows Y g) : Follows (X * Y) (g ∘ f) := by
  intro i j ne
  rw [h.entry, k (f i) j ne, mul_zero]

theorem Follows.pow {X : Mat ℚ n} {f : State n}
    (h : Follows X f) (k : ℕ) : Follows (X^k) (f^[k]) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    intro i j ne
    change j ≠ i at ne
    simp [ne.symm]
  | succ k ih =>
    rw [pow_succ, Function.iterate_succ']
    exact ih.mul h

theorem cycle (f : State n) : ∃ i k : ℕ, f^[i] = f^[i + (k+1)] := by
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => f^[m])
  rcases ne.lt_or_gt with lt | gt
  · refine ⟨i,j-i-1,?_⟩
    rw [show i + (j-i-1+1) = j by omega]
    exact e
  · refine ⟨j,i-j-1,?_⟩
    rw [show j + (i-j-1+1) = i by omega]
    exact e.symm

theorem swap_after {X U V : Mat ℚ n} {f g : State n} (hx : Follows X f)
    (hu : Follows U g) (hv : Follows V g) (stable : ∀ i, g (f i) = f i) :
    X * (U * V) = X * (V * U) := by
  ext i j
  rw [hx.entry,hx.entry,hu.entry,hv.entry,stable]
  by_cases h : j = f i
  · rw [h, mul_comm (U (f i) (f i))]
  have h' : j ≠ g (f i) := by rwa [stable]
  simp only [hu (f i) j h',hv (f i) j h',mul_zero]

noncomputable def rep (w : List Bool) : ℕ → List Bool
  | 0 => []
  | k+1 => w ++ rep w k

theorem eval_rep (p : Bool → Mat ℚ n) (w : List Bool) (k : ℕ) :
    ((rep w k).map p).prod = (w.map p).prod ^ k := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep,List.map_append,List.prod_append,ih,pow_succ']

theorem collision (u : List Bool) (k : ℕ) (z : List Bool) :
    let x := rep (u ++ [true]) (k+1)
    let y := rep (u ++ false::z) (k+1)
    x ++ y ≠ y ++ x := by
  dsimp only
  simp [rep]

/-- Zero rows are assigned arbitrary successors. Two return words
fix the same finite set of states and commute after a common prefix. -/
theorem no_free (p : Bool → Mat ℚ n) (h : ∀ b, Sparse (p b)) : ¬ FreePair p := by
  obtain ⟨f,hf⟩ := (h false).realize
  obtain ⟨g,hg⟩ := (h true).realize
  obtain ⟨i,k,e⟩ := cycle f
  let u := List.replicate i false
  let z := List.replicate k false ++ [true]
  let x := u ++ [true]
  let y := u ++ false::z
  let X := (x.map p).prod
  let Y := (y.map p).prod
  let s := g ∘ f^[i]
  have hx : Follows X s := by
    simpa [X,x,u,s] using (hf.pow i).mul hg
  have hy : Follows Y s := by
    have ey : Y = p false ^ (i+(k+1)) * p true := by
      simp [Y,y,u,z,pow_add,pow_succ',mul_assoc]
    rw [ey]
    unfold s
    rw [e]
    exact (hf.pow _).mul hg
  obtain ⟨j,l,eq⟩ := cycle s
  have key := swap_after (hx.pow j) (hx.pow (l+1)) (hy.pow (l+1)) (by
    intro a
    rw [← Function.iterate_add_apply,Nat.add_comm,← eq])
  let a := rep x (l+1)
  let b := rep y (l+1)
  let c := rep x j
  intro free
  have ha : a ≠ [] := by simp [a,rep,x]
  have same : c ++ (a ++ b) = c ++ (b ++ a) := by
    apply free
    · simp [ha]
    · simp [ha]
    simpa only [a,b,c,X,Y,List.map_append,List.prod_append,eval_rep] using key
  exact collision u l z (List.append_cancel_left same)

#print axioms Sparse.realize
#print axioms cycle
#print axioms swap_after
#print axioms no_free
end FastLaw.TM.MonoRows
