import FiniteBalls

/- Rational block substitutions.  The upper-right entry is deliberately
   arbitrary.  Only the two diagonal blocks need to be periodic. -/
namespace LawBound
open Constants
noncomputable section

variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (A : U ≃ₗ[ℚ] U) (B : V ≃ₗ[ℚ] V) (W : V →ₗ[ℚ] U)

/-- The two letters are a shear and a block diagonal map. -/
def moves : Bool → Module.End ℚ (U × V)
  | false => (LinearMap.fst ℚ U V + W.comp (LinearMap.snd ℚ U V)).prod (LinearMap.snd ℚ U V)
  | true => A.toLinearMap.prodMap B.toLinearMap

theorem moves_false (x : U × V) : moves A B W false x = (x.1 + W x.2,x.2) := rfl
theorem moves_true (x : U × V) : moves A B W true x = (A x.1,B x.2) := rfl

def Tri (g : Module.End ℚ (U × V)) (n : ℕ) : Prop :=
  ∃ w : V → U, ∀ x y, g (x,y) = ((A^n) x + w y, (B^n) y)

theorem tri_mul {g h : Module.End ℚ (U × V)} {i j : ℕ}
    (hg : Tri A B g i) (hh : Tri A B h j) : Tri A B (g*h) (i+j) := by
  obtain ⟨u,hu⟩ := hg
  obtain ⟨v,hv⟩ := hh
  refine ⟨fun y => (A^i) (v y) + u ((B^j) y),?_⟩
  intro x y
  rw [mul_apply_eq_comp,hv,hu,map_add,add_assoc,pow_add,pow_add,
    mul_apply_eq_comp,mul_apply_eq_comp]

theorem tri_moves (i : Bool) : ∃ n, Tri A B (moves A B W i) n := by
  cases i
  · exact ⟨0,W,fun x y => by rw [moves_false,pow_zero,pow_zero]; rfl⟩
  · exact ⟨1,fun _ => 0,fun x y => by rw [moves_true,pow_one,pow_one,add_zero]⟩

theorem tri_pow {g : Module.End ℚ (U × V)} {i : ℕ}
    (hg : Tri A B g i) (k : ℕ) : Tri A B (g^k) (k*i) := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul]
    exact ⟨fun _ => 0,fun x y => by rw [one_apply_eq_self,add_zero,pow_zero,pow_zero]; rfl⟩
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact tri_mul A B ih hg

theorem shear_power {g : Module.End ℚ (U × V)} {i k : ℕ} (hg : Tri A B g i)
    (ha : A^k = 1) (hb : B^k = 1) :
    ∃ w : V → U, ∀ x y, (g^k) (x,y) = (x + w y,y) := by
  obtain ⟨w,e⟩ := tri_pow A B hg k
  refine ⟨w, fun x y => ?_⟩
  rw [e,pow_mul,pow_mul,ha,hb,one_pow,one_pow]
  rfl

theorem tri_powers_commute {g h : Module.End ℚ (U × V)} {i j k : ℕ}
    (hg : Tri A B g i) (hh : Tri A B h j) (ha : A^k = 1) (hb : B^k = 1) :
    (g^k)*(h^k) = (h^k)*(g^k) := by
  obtain ⟨u,hu⟩ := shear_power A B hg ha hb
  obtain ⟨v,hv⟩ := shear_power A B hh ha hb
  apply LinearMap.ext
  rintro ⟨x,y⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,hv,hu,hu,hv,add_right_comm]

theorem slow_of_commuting_powers {d : ℕ} (hd : 0 < d) (p : Bool → Square ℚ d)
    {k : ℕ} (hk : 0 < k)
    (comm : ∀ x ∈ Subsemigroup.closure (Set.range (two p)),
      ∀ y ∈ Subsemigroup.closure (Set.range (two p)), x^k*y^k = y^k*x^k) :
    WG.Journal.Subexp (two p) := by
  have h := WG.Public.matrix (two p) hd (by decide)
  apply ((WG.Journal.real_ball_iff _).trans (h.1.trans h.2)).mpr
  refine ⟨List.replicate k false ++ List.replicate k true,
    List.replicate k true ++ List.replicate k false,?_,?_,?_,?_⟩
  · cases k with
    | zero => contradiction
    | succ k => simp [List.replicate_succ]
  · cases k with
    | zero => contradiction
    | succ k => simp [List.replicate_succ]
  · cases k with
    | zero => contradiction
    | succ k => simp [List.replicate_succ]
  · intro q hq
    simp only [List.map_append,List.map_replicate,List.prod_append,List.prod_replicate]
    exact comm _ (hq false) _ (hq true)

theorem block_slow {d : ℕ} (hd : 0 < d) (ha : IsOfFinOrder A) (hb : IsOfFinOrder B)
    (f : Module.End ℚ (U × V) →* Square ℚ d) :
    WG.Journal.Subexp (two (f ∘ moves A B W)) := by
  let R : Subsemigroup (Square ℚ d) := {
    carrier := {x | ∃ g n, Tri A B g n ∧ f g = x}
    mul_mem' := by
      rintro _ _ ⟨g,i,hg,rfl⟩ ⟨h,j,hh,rfl⟩
      exact ⟨g*h,i+j,tri_mul A B hg hh,map_mul _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two (f ∘ moves A B W))) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := tri_moves A B W (decide (i=1))
    exact ⟨_,j,hj,rfl⟩
  apply slow_of_commuting_powers hd _ (Nat.mul_pos ha.orderOf_pos hb.orderOf_pos)
  intro x hx y hy
  obtain ⟨g,i,hg,rfl⟩ := le hx
  obtain ⟨h,j,hh,rfl⟩ := le hy
  rw [← map_pow,← map_pow,← map_mul,← map_mul]
  apply congrArg f
  apply tri_powers_commute A B hg hh
  · rw [pow_mul,pow_orderOf_eq_one,one_pow]
  · rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]

variable [FiniteDimensional ℚ U] [FiniteDimensional ℚ V]

/-- Every common law for dimension d holds on both block moves in a
    direct sum of total dimension at most d. -/
theorem block_law {d : ℕ} {u v : List Bool} (hd : 0 < d) (law : Common ℚ d u v)
    (A : U ≃ₗ[ℚ] U) (B : V ≃ₗ[ℚ] V) (W : V →ₗ[ℚ] U)
    (ha : IsOfFinOrder A) (hb : IsOfFinOrder B)
    (dim : Module.finrank ℚ U + Module.finrank ℚ V ≤ d) :
    (u.map (moves A B W)).prod = (v.map (moves A B W)).prod := by
  have le : Module.finrank ℚ (U × V) ≤ d := by rw [Module.finrank_prod]; exact dim
  obtain ⟨g,hg⟩ := pad ℚ le
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ (U × V))
  let f := g.comp e.toMonoidHom
  have inj : Function.Injective f := hg.comp e.injective
  apply inj
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  apply law 2 (by decide) _ (block_slow A B W hd ha hb f)
  intro i
  apply Subsemigroup.subset_closure
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

#check moves_false
#check moves_true
#check block_law
#print axioms block_slow
#print axioms block_law
end
end LawBound
