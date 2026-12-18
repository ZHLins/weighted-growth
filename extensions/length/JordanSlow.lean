import JordanMoves

/- A positive law for the two rational Jordan tests.  In the coordinate
   filtration the homogeneous coordinate comes first.  Squaring first
   makes every diagonal entry one, even at eigenvalue -1. -/
namespace LawBound
open Constants Shift
noncomputable section

namespace Jordan
variable {n : ℕ}

def Stage (r : ℕ) (z : Space n) : Prop :=
  (0 < r → z.2 = 0) ∧ ∀ j : Fin n, j.val + 1 < r → z.1 j = 0

def Diag (g : End n) (a : ℚ) : Prop :=
  (∀ z, (g z).2 = z.2) ∧
  ∀ j : Fin n, ∀ z, Stage (j.val + 1) z → (g z).1 j = a * z.1 j

theorem Diag.stable {g : End n} {a : ℚ} (hg : Diag g a)
    {r : ℕ} {z : Space n} (hz : Stage r z) : Stage r (g z) := by
  refine ⟨fun h => by rw [hg.1,hz.1 h],fun j hj => ?_⟩
  have e : Stage (j.val + 1) z :=
    ⟨fun _ => hz.1 (by omega),fun i hi => hz.2 i (by omega)⟩
  rw [hg.2 j z e,hz.2 j hj,mul_zero]

theorem Diag.mul {g h : End n} {a b : ℚ} (hg : Diag g a) (hh : Diag h b) :
    Diag (g*h) (a*b) := by
  refine ⟨fun z => by rw [mul_apply_eq_comp,hg.1,hh.1],fun j z hz => ?_⟩
  rw [mul_apply_eq_comp,hg.2 j _ (hh.stable hz),hh.2 j z hz,mul_assoc]

def Signed (g : End n) : Prop := ∃ a : ℚ, a*a = 1 ∧ Diag g a

theorem signed_letters (n : ℕ) (c : ℚ) (hc : c = 1 ∨ c = -1) (b : Bool) :
    Signed (jordan n c b) := by
  cases b
  · refine ⟨1,one_mul _,fun _ => rfl,fun j z hz => ?_⟩
    simp [jordan_false,hz.1 (by omega)]
  · refine ⟨c,by rcases hc with rfl | rfl <;> norm_num,fun _ => rfl,fun j z hz => ?_⟩
    rw [jordan_true]
    dsimp only
    split
    · exact add_zero _
    · rw [hz.2 ⟨j.val-1,by omega⟩ (by dsimp; omega),add_zero]

theorem Signed.mul {g h : End n} (hg : Signed g) (hh : Signed h) : Signed (g*h) := by
  obtain ⟨a,ha,ga⟩ := hg
  obtain ⟨b,hb,gb⟩ := hh
  exact ⟨a*b,by rw [mul_mul_mul_comm,ha,hb,one_mul],ga.mul gb⟩

theorem Signed.square {g : End n} (hg : Signed g) : Diag (g*g) 1 := by
  obtain ⟨a,ha,ga⟩ := hg
  exact ha ▸ ga.mul ga

def Raises (k : ℕ) (g : End n) : Prop :=
  ∀ r z, Stage r z → Stage (r+k) (g z)

theorem Diag.raises {g : End n} (hg : Diag g 1) : Raises 1 (g-1) := by
  intro r z hz
  refine ⟨fun _ => by simp [hg.1],fun j hj => ?_⟩
  have hs : Stage (j.val+1) z :=
    ⟨fun _ => hz.1 (by omega),fun i hi => hz.2 i (by omega)⟩
  simp [hg.2 j z hs]

theorem Raises.sub {g h : End n} {k : ℕ} (hg : Raises k g) (hh : Raises k h) :
    Raises k (g-h) := by
  intro r z hz
  refine ⟨fun hr => ?_,fun j hj => ?_⟩
  · simp [(hg r z hz).1 hr,(hh r z hz).1 hr]
  · simp [(hg r z hz).2 j hj,(hh r z hz).2 j hj]

theorem Raises.mul {g h : End n} {k l : ℕ} (hg : Raises k g) (hh : Raises l h) :
    Raises (k+l) (g*h) := by
  intro r z hz
  rw [mul_apply_eq_comp,Nat.add_comm k l,← Nat.add_assoc]
  exact hg _ _ (hh _ _ hz)

theorem step {g h : End n} {k : ℕ} (hh : Diag h 1) (he : Raises k (g-h)) :
    Raises (k+1) (g*h - h*g) := by
  have left := he.mul hh.raises
  have right := hh.raises.mul he
  rw [Nat.add_comm 1 k] at right
  have eq : g*h - h*g = (g-h)*(h-1) - (h-1)*(g-h) := by
    simp only [mul_sub,sub_mul,mul_one,one_mul]
    abel
  rw [eq]
  exact left.sub right

/-- Start at the two squares, then replace each pair by its two products. -/
theorem iterate (n k : ℕ) : ∃ u v : List Bool, ∀ p : Bool → End n, (∀ b, Signed (p b)) →
    let g := ((false::u).map p).prod
    let h := ((true::v).map p).prod
    Diag g 1 ∧ Diag h 1 ∧ Raises (k+1) (g-h) := by
  induction k with
  | zero =>
    refine ⟨[false],[true],fun p hp => ?_⟩
    have hg := (hp false).square
    have hh := (hp true).square
    have he := hg.raises.sub hh.raises
    rw [sub_sub_sub_cancel_right] at he
    simpa using And.intro hg (And.intro hh he)
  | succ k ih =>
    obtain ⟨u,v,ih⟩ := ih
    refine ⟨u ++ (true::v),v ++ (false::u),fun p hp => ?_⟩
    obtain ⟨hg,hh,he⟩ := ih p hp
    have gh := hg.mul hh
    have hg' := hh.mul hg
    rw [one_mul] at gh hg'
    change Diag ((((false::u) ++ (true::v)).map p).prod) 1 ∧
      Diag ((((true::v) ++ (false::u)).map p).prod) 1 ∧
      Raises (k+1+1) ((((false::u) ++ (true::v)).map p).prod -
        (((true::v) ++ (false::u)).map p).prod)
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append]
    exact ⟨gh,hg',step hh he⟩

theorem top {g h : End n} (he : Raises (n+1) (g-h)) : g = h := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro z
  have h0 := he 0 z ⟨fun a => False.elim (by omega),fun j hj => False.elim (by omega)⟩
  exact Prod.ext (funext fun j => h0.2 j (by omega)) (h0.1 (by omega))

theorem slow {d : ℕ} (hd : 0 < d) (c : ℚ) (hc : c = 1 ∨ c = -1)
    (f : End n →* Square ℚ d) : WG.Journal.Subexp (two (f ∘ jordan n c)) := by
  let R : Subsemigroup (Square ℚ d) := {
    carrier := {x | ∃ g, Signed g ∧ f g = x}
    mul_mem' := by
      rintro _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      exact ⟨g*h,hg.mul hh,map_mul _ _ _⟩ }
  have le : Subsemigroup.closure (Set.range (two (f ∘ jordan n c))) ≤ R := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,signed_letters n c hc (decide (i=1)),rfl⟩
  have h := WG.Public.matrix (two (f ∘ jordan n c)) hd (by decide)
  apply ((WG.Journal.real_ball_iff _).trans (h.1.trans h.2)).mpr
  obtain ⟨u,v,e⟩ := iterate n n
  refine ⟨false::u,true::v,by simp,by simp,by simp,?_⟩
  intro p hp
  have lift (i : Bool) : ∃ g, Signed g ∧ f g = p i := le (hp i)
  choose q hq eq using lift
  have t := congrArg f (top (e q hq).2.2)
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map,
    (show f ∘ q = p from funext eq)] at t
  exact t

end Jordan

/-- Every rational common law passes both Jordan substitutions. -/
theorem jordan_law {n : ℕ} {u v : List Bool} (hd : 0 < n) (law : Common ℚ (n+1) u v)
    (c : ℚ) (hc : c = 1 ∨ c = -1) :
    (u.map (jordan n c)).prod = (v.map (jordan n c)).prod := by
  have le : Module.finrank ℚ (Space n) ≤ n+1 := by
    simp [Space,Module.finrank_prod]
  obtain ⟨g,hg⟩ := pad ℚ le
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℚ (Space n))
  let f := g.comp e.toMonoidHom
  have inj : Function.Injective f := hg.comp e.injective
  apply inj
  rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
  apply law 2 (by decide) _ (Jordan.slow (lt_trans hd (Nat.lt_succ_self n)) c hc f)
  intro i
  apply Subsemigroup.subset_closure
  cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

#check jordan_law
#print axioms Jordan.step
#print axioms Jordan.iterate
#print axioms Jordan.slow
#print axioms jordan_law
end
end LawBound
