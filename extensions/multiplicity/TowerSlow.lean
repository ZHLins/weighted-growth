import TowerMoves

/- The filtration is by blocks, starting with V, then the n copies of U.
   After one common exponent kills all diagonal multipliers, each round
   of the positive word recursion advances the filtration by one block. -/
namespace LawBound
open Constants
noncomputable section

namespace Tower
abbrev Space (n : ℕ) (U V : IntermediateField ℚ ℂ) := (Fin n → U) × V
abbrev End (n : ℕ) (U V : IntermediateField ℚ ℂ) := Module.End ℚ (Space n U V)

variable {n : ℕ} {U V : IntermediateField ℚ ℂ}

def Stage (r : ℕ) (z : Space n U V) : Prop :=
  (0 < r → z.2 = 0) ∧ ∀ j : Fin n, j.val + 1 < r → z.1 j = 0

def Diag (g : End n U V) (a : U) (b : V) : Prop :=
  (∀ z, (g z).2 = b * z.2) ∧
  ∀ j : Fin n, ∀ z, Stage (j.val + 1) z → (g z).1 j = a * z.1 j

theorem Diag.stable {g : End n U V} {a : U} {b : V} (hg : Diag g a b)
    {r : ℕ} {z : Space n U V} (hz : Stage r z) : Stage r (g z) := by
  refine ⟨fun h => by rw [hg.1,hz.1 h,mul_zero],fun j hj => ?_⟩
  have e : Stage (j.val + 1) z :=
    ⟨fun _ => hz.1 (by omega),fun i hi => hz.2 i (by omega)⟩
  rw [hg.2 j z e,hz.2 j hj,mul_zero]

theorem Diag.mul {g h : End n U V} {a a' : U} {b b' : V}
    (hg : Diag g a b) (hh : Diag h a' b') : Diag (g*h) (a*a') (b*b') := by
  refine ⟨fun z => by rw [mul_apply_eq_comp,hg.1,hh.1,mul_assoc],fun j z hz => ?_⟩
  rw [mul_apply_eq_comp,hg.2 j _ (hh.stable hz),hh.2 j z hz,mul_assoc]

theorem Diag.pow {g : End n U V} {a : U} {b : V} (hg : Diag g a b) (r : ℕ) :
    Diag (g^r) (a^r) (b^r) := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,pow_zero]
    exact ⟨fun z => by simp,fun j z _ => by simp⟩
  | succ r ih =>
    rw [pow_succ,pow_succ,pow_succ]
    exact ih.mul hg

def Period (r : ℕ) (g : End n U V) : Prop :=
  ∃ (a : U) (b : V), a^r = 1 ∧ b^r = 1 ∧ Diag g a b

theorem period_letters (n : ℕ) (a : U) (b : V) (W : V →ₗ[ℚ] U)
    {r : ℕ} (ha : a^r = 1) (hb : b^r = 1) (i : Bool) :
    Period r (tower n a b W i) := by
  cases i
  · refine ⟨1,1,one_pow _,one_pow _,fun z => by simp [tower_false],fun j z hz => ?_⟩
    simp [tower_false,hz.1 (by omega)]
  · refine ⟨a,b⁻¹,ha,by rw [inv_pow,hb,inv_one],fun _ => rfl,fun j z hz => ?_⟩
    rw [tower_true]
    dsimp only
    split
    · exact add_zero _
    · rw [hz.2 ⟨j.val-1,by omega⟩ (by dsimp; omega),add_zero]

theorem Period.mul {r : ℕ} {g h : End n U V} (hg : Period r g) (hh : Period r h) :
    Period r (g*h) := by
  obtain ⟨a,b,ha,hb,ga⟩ := hg
  obtain ⟨c,d,hc,hd,gb⟩ := hh
  exact ⟨a*c,b*d,by rw [mul_pow,ha,hc,one_mul],by rw [mul_pow,hb,hd,one_mul],ga.mul gb⟩

theorem Period.kill {r : ℕ} {g : End n U V} (hg : Period r g) : Diag (g^r) 1 1 := by
  obtain ⟨a,b,ha,hb,ga⟩ := hg
  have h := ga.pow r
  rwa [ha,hb] at h

def Raises (k : ℕ) (g : End n U V) : Prop :=
  ∀ r z, Stage r z → Stage (r+k) (g z)

theorem Diag.raises {g : End n U V} (hg : Diag g 1 1) : Raises 1 (g-1) := by
  intro r z hz
  refine ⟨fun _ => by simp [hg.1],fun j hj => ?_⟩
  have hs : Stage (j.val+1) z :=
    ⟨fun _ => hz.1 (by omega),fun i hi => hz.2 i (by omega)⟩
  simp [hg.2 j z hs]

theorem Raises.sub {g h : End n U V} {k : ℕ} (hg : Raises k g) (hh : Raises k h) :
    Raises k (g-h) := by
  intro r z hz
  refine ⟨fun hr => ?_,fun j hj => ?_⟩
  · simp [(hg r z hz).1 hr,(hh r z hz).1 hr]
  · simp [(hg r z hz).2 j hj,(hh r z hz).2 j hj]

theorem Raises.mul {g h : End n U V} {k l : ℕ} (hg : Raises k g) (hh : Raises l h) :
    Raises (k+l) (g*h) := by
  intro r z hz
  rw [mul_apply_eq_comp,Nat.add_comm k l,← Nat.add_assoc]
  exact hg _ _ (hh _ _ hz)

theorem step {g h : End n U V} {k : ℕ} (hh : Diag h 1 1) (he : Raises k (g-h)) :
    Raises (k+1) (g*h - h*g) := by
  have left := he.mul hh.raises
  have right := hh.raises.mul he
  rw [Nat.add_comm 1 k] at right
  have eq : g*h - h*g = (g-h)*(h-1) - (h-1)*(g-h) := by
    simp only [mul_sub,sub_mul,mul_one,one_mul]
    abel
  rw [eq]
  exact left.sub right

/-- The words start with different letters and are independent of the substitution. -/
theorem iterate (U V : IntermediateField ℚ ℂ) (n k : ℕ) {r : ℕ} (hr : 0 < r) :
    ∃ u v : List Bool, ∀ p : Bool → End n U V, (∀ i, Period r (p i)) →
    let g := ((false::u).map p).prod
    let h := ((true::v).map p).prod
    Diag g 1 1 ∧ Diag h 1 1 ∧ Raises (k+1) (g-h) := by
  induction k with
  | zero =>
    cases r with
    | zero => contradiction
    | succ r =>
      refine ⟨List.replicate r false,List.replicate r true,fun p hp => ?_⟩
      have hg := (hp false).kill
      have hh := (hp true).kill
      have he := hg.raises.sub hh.raises
      rw [sub_sub_sub_cancel_right] at he
      simpa only [List.map_cons,List.map_replicate,List.prod_cons,List.prod_replicate,
        pow_succ'] using And.intro hg (And.intro hh he)
  | succ k ih =>
    obtain ⟨u,v,ih⟩ := ih
    refine ⟨u ++ (true::v),v ++ (false::u),fun p hp => ?_⟩
    obtain ⟨hg,hh,he⟩ := ih p hp
    have gh := hg.mul hh
    have hg' := hh.mul hg
    simp only [one_mul] at gh hg'
    change Diag ((((false::u) ++ (true::v)).map p).prod) 1 1 ∧
      Diag ((((true::v) ++ (false::u)).map p).prod) 1 1 ∧
      Raises (k+1+1) ((((false::u) ++ (true::v)).map p).prod -
        (((true::v) ++ (false::u)).map p).prod)
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append]
    exact ⟨gh,hg',step hh he⟩

theorem top {g h : End n U V} (he : Raises (n+1) (g-h)) : g = h := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro z
  have h0 := he 0 z ⟨fun a => False.elim (by omega),fun j hj => False.elim (by omega)⟩
  exact Prod.ext (funext fun j => h0.2 j (by omega)) (h0.1 (by omega))

theorem slow {d : ℕ} (hd : 0 < d) (a : U) (b : V) (W : V →ₗ[ℚ] U)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (f : End n U V →* Square ℚ d) :
    WG.Journal.Subexp (two (f ∘ tower n a b W)) := by
  let r := orderOf a * orderOf b
  have hr : 0 < r := Nat.mul_pos ha.orderOf_pos hb.orderOf_pos
  have ea : a^r = 1 := by unfold r; rw [pow_mul,pow_orderOf_eq_one,one_pow]
  have eb : b^r = 1 := by unfold r; rw [Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
  let R : Subsemigroup (Square ℚ d) := {
    carrier := {x | ∃ g, Period r g ∧ f g = x}
    mul_mem' := by
      rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      exact ⟨g*h,hg.mul hh,map_mul _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two (f ∘ tower n a b W))) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,period_letters n a b W ea eb (decide (i=1)),rfl⟩
  have h := WG.Public.matrix (two (f ∘ tower n a b W)) hd (by decide)
  apply ((WG.Journal.real_ball_iff _).trans (h.1.trans h.2)).mpr
  obtain ⟨u,v,e⟩ := iterate U V n n hr
  refine ⟨false::u,true::v,by simp,by simp,by simp,?_⟩
  intro p hp
  have lift (i : Bool) : ∃ g, Period r g ∧ f g = p i := le (hp i)
  choose q hq eq using lift
  have t := congrArg f (top (e q hq).2.2)
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map,
    (show f ∘ q = p from funext eq)] at t
  exact t

end Tower

variable {U V : IntermediateField ℚ ℂ}

/-- A rational common law passes every two-field Jordan test in the dimension budget. -/
theorem tower_law {d n : ℕ} {u v : List Bool} [FiniteDimensional ℚ U] [FiniteDimensional ℚ V]
    (hd : 0 < d) (law : Common ℚ d u v) (a : U) (b : V) (W : V →ₗ[ℚ] U)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (dim : n * Module.finrank ℚ U + Module.finrank ℚ V ≤ d) :
    (u.map (tower n a b W)).prod = (v.map (tower n a b W)).prod := by
  have le : Module.finrank ℚ (Tower.Space n U V) ≤ d := by
    simpa [Tower.Space,Module.finrank_prod,Module.finrank_pi_fintype] using dim
  obtain ⟨g,hg⟩ := pad ℚ le
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ (Tower.Space n U V))
  let f := g.comp e.toMonoidHom
  have inj : Function.Injective f := hg.comp e.injective
  apply inj
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  apply law 2 (by decide) _ (Tower.slow hd a b W ha hb f)
  intro i
  apply Subsemigroup.subset_closure
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

#check tower_law
#print axioms Tower.step
#print axioms Tower.iterate
#print axioms Tower.slow
#print axioms tower_law
end
end LawBound
