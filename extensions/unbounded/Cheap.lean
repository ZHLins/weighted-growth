import Further

namespace FCGrowth
open WG.Rate

variable {G X : Type} [Group G]

def stock (f : X → G) (wt : X → ℕ) (K : ℕ) : Set G :=
  ⋃ x ∈ letters wt K, Set.range (fun g : G => g * f x * g⁻¹)

def part (S : Set G) (x : S) : Subgroup.closure S :=
  ⟨x.val,Subgroup.subset_closure x.property⟩

def low (S : Set G) (n : ℕ) : Set G :=
  insert 1 (Subtype.val '' products (part S) (fun _ => 1) n)

theorem collect (f : X → G) (wt : X → ℕ) (pos : ∀ x, 1 ≤ wt x)
    (K : ℕ) (w : List X) (n : ℕ) (bd : (w.map wt).sum ≤ n) :
    ∃ a : List (stock f wt K), a.length ≤ n ∧
      (w.map f).prod =
        ((w.filter (fun x => decide (K ≤ wt x))).map f).prod *
          ((a.map (part (stock f wt K))).prod : Subgroup.closure _).val := by
  induction w generalizing n with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons x w ih =>
    simp only [List.map_cons,List.sum_cons] at bd
    have := pos x
    obtain ⟨a,h,e⟩ := ih (n-1) (by omega)
    rw [List.map_cons,List.prod_cons,e,List.filter_cons]
    by_cases hK : K ≤ wt x
    · exact ⟨a,by omega,by simp [hK,mul_assoc]⟩
    · let g := ((w.filter (fun i => decide (K ≤ wt i))).map f).prod
      let z : stock f wt K :=
        ⟨g⁻¹ * f x * g,Set.mem_biUnion (show x ∈ letters wt K from (not_le.mp hK).le)
          ⟨g⁻¹,by simp⟩⟩
      refine ⟨z :: a, by simp only [List.length_cons]; omega,?_⟩
      simp only [hK,decide_false,Bool.false_eq_true,ite_false,List.map_cons,List.prod_cons,
        Subgroup.coe_mul]
      change f x * (g * _) = g * ((g⁻¹ * f x * g) * _)
      simp [← mul_assoc]

theorem lowBound (S : Set G) (hs : S.Finite) (vg : Group.IsVirtuallyNilpotent (Subgroup.closure S))
    (t : ℕ) (ht : 0 < t) :
    ∃ C : ℕ, ∀ n, (low S n).Finite ∧ (low S n).ncard * t^n ≤ C*(t+1)^n := by
  classical
  let w := fun _ : S => (1:ℕ)
  let _ : Fintype S := hs.fintype
  obtain ⟨fin,r⟩ := basic vg (part S) w (fun _ => le_rfl) (fun _ => Set.toFinite _)
  have z : omegaRate (fun n => (letters w n).ncard) ≤ omegaRate (fun _ => 0) := by
    apply WG.Rate.compare _ _ 0
    intro p q _ hp _ t _
    refine ⟨Nat.card S,fun n => ?_⟩
    simp only [pow_zero,mul_one]
    exact Nat.mul_le_mul (Set.ncard_le_card _) (Nat.pow_le_pow_left hp.le n)
  have hz : omegaRate (fun _ => 0) = 0 := by simp [omegaRate,Filter.limsup_const]
  rw [hz] at z
  have gap : 1 < ((t+1 : ℕ) : ℝ) / (t:ℝ) := by
    rw [one_lt_div (by exact_mod_cast ht)]
    exact_mod_cast Nat.lt_succ_self t
  obtain ⟨C,hC⟩ := globalBound _ ht (Nat.lt_succ_self t)
    ((r.trans z).trans_lt (ENNReal.ofReal_pos.mpr (Real.log_pos gap)))
  refine ⟨C+1,fun n => ⟨((fin n).image Subtype.val).insert _,?_⟩⟩
  unfold low
  have le := Set.ncard_insert_le (1:G)
    (Subtype.val '' products (part S) w n)
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at le
  apply le_trans (Nat.mul_le_mul_right (t^n) le)
  rw [Nat.add_mul,Nat.add_mul,one_mul,one_mul]
  exact Nat.add_le_add (hC n) (Nat.pow_le_pow_left (by omega) _)

#print axioms collect
#print axioms lowBound
end FCGrowth
