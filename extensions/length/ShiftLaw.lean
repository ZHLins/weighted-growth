import RunPolynomial

/- Reading initial runs by a rational nilpotent shift.  Its noninvertibility
   matters here.  The two generators nevertheless satisfy a positive law. -/
namespace LawBound
open Constants Polynomial
noncomputable section

namespace Shift
abbrev Space (n : ℕ) := (Fin n → ℚ) × ℚ
abbrev End (n : ℕ) := Module.End ℚ (Space n)

def letters (n : ℕ) : Bool → End n
  | false => {
      toFun := fun z => (fun j => (if j.val = 0 then z.2 else 0) + z.1 j,z.2)
      map_add' := by
        intro z t
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,add_add_add_comm]
      map_smul' := by
        intro c z
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h,mul_add] }
  | true => {
      toFun := fun z =>
        (fun j => if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩,z.2)
      map_add' := by
        intro z t
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h]
      map_smul' := by
        intro c z
        refine Prod.ext ?_ rfl
        funext j
        by_cases h : j.val = 0 <;> simp [h] }

variable {n : ℕ}

def Agree (r : ℕ) (z t : Space n) : Prop :=
  z.2 = t.2 ∧ ∀ j : Fin n, j.val < r → z.1 j = t.1 j

def Translation (g : End n) : Prop :=
  ∃ a : ℚ → Fin n → ℚ, ∀ z, (g z).1 = a z.2 + z.1

def Advances (g : End n) : Prop :=
  ∀ r z t, Agree r z t → Agree (r+1) (g z) (g t)

def Good (g : End n) : Prop :=
  (∀ z, (g z).2 = z.2) ∧ (Translation g ∨ Advances g)

theorem good_letters (n : ℕ) (b : Bool) : Good (letters n b) := by
  cases b
  · exact ⟨fun _ => rfl,Or.inl ⟨fun a j => if j.val = 0 then a else 0,fun _ => rfl⟩⟩
  · refine ⟨fun _ => rfl,Or.inr ?_⟩
    intro r z t e
    refine ⟨e.1,fun j hj => ?_⟩
    change (if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩) =
      (if j.val = 0 then 0 else t.1 ⟨j.val-1,by omega⟩)
    split
    · rfl
    · exact e.2 _ (by dsimp; omega)

theorem Good.preserves {g : End n} (hg : Good g) {r : ℕ} {z t : Space n}
    (e : Agree r z t) : Agree r (g z) (g t) := by
  refine ⟨by rw [hg.1,hg.1,e.1],fun j hj => ?_⟩
  rcases hg.2 with ⟨a,ha⟩ | h
  · rw [ha,ha,Pi.add_apply,Pi.add_apply,e.1,e.2 j hj]
  · exact (h _ _ _ e).2 j (by omega)

theorem pair {g h : End n} (hg : Good g) (hh : Good h) :
    (Translation g ∧ Translation h) ∨ Advances (g*h) := by
  rcases hg.2 with gt | ga
  · rcases hh.2 with ht | ha
    · exact Or.inl ⟨gt,ht⟩
    · exact Or.inr fun r z t e => hg.preserves (ha r z t e)
  · exact Or.inr fun r _ _ e => ga r _ _ (hh.preserves e)

theorem good_mul {g h : End n} (hg : Good g) (hh : Good h) : Good (g*h) := by
  refine ⟨fun z => by rw [mul_apply_eq_comp,hg.1,hh.1],?_⟩
  rcases pair hg hh with ⟨⟨a,ha⟩,⟨b,hb⟩⟩ | e
  · left
    exact ⟨a+b,fun z => by rw [mul_apply_eq_comp,ha,hb,hh.1,Pi.add_apply,add_assoc]⟩
  · exact Or.inr e

theorem forget {g : End n} (ga : Advances g) (z t : Space n) (e : z.2 = t.2) :
    (g^n) z = (g^n) t := by
  have h (r : ℕ) : Agree r ((g^r) z) ((g^r) t) := by
    induction r with
    | zero => rw [pow_zero]; exact ⟨e,fun j hj => False.elim (by omega)⟩
    | succ r ih =>
      rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      exact ga _ _ _ ih
  exact Prod.ext (funext fun j => (h n).2 j j.isLt) (h n).1

/-- Either both maps commute or their product advances the prefix. -/
theorem positive_law {g h : End n} (hg : Good g) (hh : Good h) :
    (g*h)^n * (g*h) = (g*h)^n * (h*g) := by
  rcases pair hg hh with ⟨⟨a,ha⟩,⟨b,hb⟩⟩ | e
  · apply congrArg ((g*h)^n * ·)
    apply LinearMap.ext
    intro z
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    apply Prod.ext
    · rw [ha,hb,hb,ha,hg.1,hh.1,add_left_comm]
    · rw [hg.1,hh.1,hh.1,hg.1]
  · apply LinearMap.ext
    intro z
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    apply forget e
    simp only [mul_apply_eq_comp,hg.1,hh.1]

theorem slow {d : ℕ} (hd : 0 < d) (f : End n →* Square ℚ d) :
    WG.Journal.Subexp (two (f ∘ letters n)) := by
  let R : Subsemigroup (Square ℚ d) := {
    carrier := {x | ∃ g, Good g ∧ f g = x}
    mul_mem' := by
      rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      exact ⟨g*h,good_mul hg hh,map_mul _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two (f ∘ letters n))) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,good_letters n (decide (i=1)),rfl⟩
  have h := WG.Public.matrix (two (f ∘ letters n)) hd (by decide)
  apply ((WG.Journal.real_ball_iff _).trans (h.1.trans h.2)).mpr
  let l := (List.replicate n [false,true]).flatten
  refine ⟨l ++ [false,true], l ++ [true,false],by simp,by simp,by simp,?_⟩
  intro p hp
  obtain ⟨g,hg,eg⟩ := le (hp false)
  obtain ⟨k,hk,ek⟩ := le (hp true)
  have val : (l.map p).prod = (p false * p true)^n := by
    simp [l,List.map_flatten,List.prod_flatten]
  simp only [List.map_append,List.prod_append,val,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one,← eg,← ek,← map_mul,← map_pow,positive_law hg hk]

theorem read (w : List Bool) :
    let z := (w.map (letters n)).prod (0,1)
    z.2 = 1 ∧ ∀ j : Fin n, (z.1 j : ℂ) = (runs w).coeff j.val := by
  induction w with
  | nil => simp [runs_nil]
  | cons b w ih =>
    let z := (w.map (letters n)).prod (0,1)
    have ez : z.2 = 1 := ih.1
    dsimp only [List.map_cons,List.prod_cons,mul_apply_eq_comp]
    cases b
    · refine ⟨ez,fun j => ?_⟩
      change (↑((if j.val = 0 then z.2 else 0) + z.1 j) : ℂ) = _
      rw [runs_false,coeff_add,coeff_one,Rat.cast_add,ez,ih.2]
      split <;> simp_all
    · refine ⟨ez,fun j => ?_⟩
      change (↑(if j.val = 0 then 0 else z.1 ⟨j.val-1,by omega⟩) : ℂ) = _
      rw [runs_true]
      rcases j with ⟨_ | j,hj⟩
      · simp
      · simpa [coeff_X_mul] using ih.2 ⟨j,by omega⟩

end Shift

/-- A common law must agree in the first d-1 run coefficients. -/
theorem initial_equal {d : ℕ} (hd : 2 ≤ d) {u v : List Bool} (law : Common ℚ d u v)
    (j : ℕ) (hj : j < d - 1) : (runs u).coeff j = (runs v).coeff j := by
  let n := d - 1
  have le : Module.finrank ℚ (Shift.Space n) ≤ d := by
    simp [Shift.Space,Module.finrank_prod,n]
    omega
  obtain ⟨g,hg⟩ := pad ℚ le
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ (Shift.Space n))
  let f := g.comp e.toMonoidHom
  have inj : Function.Injective f := hg.comp e.injective
  have eq : (u.map (Shift.letters n)).prod = (v.map (Shift.letters n)).prod := by
    apply inj
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    apply law 2 (by decide) _ (Shift.slow (by omega) f)
    intro i
    apply Subsemigroup.subset_closure
    cases i
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  let i : Fin n := ⟨j,hj⟩
  have h := (Shift.read (n := n) u).2 i
  rw [eq] at h
  exact h.symm.trans ((Shift.read (n := n) v).2 i)

#check initial_equal
#print axioms Shift.positive_law
#print axioms Shift.slow
#print axioms Shift.read
#print axioms initial_equal
end
end LawBound
