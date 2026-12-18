import NearQuartic

/- Sharpening the rational exponent. The quotient of two distinct
   eigenvalues needs at most d(d-1) degrees. A prime power, but not
   necessarily an arbitrary composite order, is at most twice its totient. -/
namespace ShortLaw

/-- The lcm of the relevant orders, truncated at twice the degree bound. -/
def Q (d : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 * (d*(d-1)))).filter
    (fun j => j.totient ≤ (d*(d-1)))).lcm id

theorem orderDvd {d j : ℕ} (pos : 0 < j) (ht : j.totient ≤ (d*(d-1))) : j ∣ Q d := by
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p n hp hn =>
    have upper : p^n ≤ 2 * (d*(d-1)) := by
      refine le_trans ?_ (Nat.mul_le_mul_left 2 ht)
      cases n with
      | zero => contradiction
      | succ n =>
        have two := hp.two_le
        rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_left_comm 2]
        exact Nat.mul_le_mul_left _ (by omega)
    exact Finset.dvd_lcm (f := id) (b := p^n)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨pos,upper⟩,ht⟩)
  | coprime a b ha hb h ia ib =>
    have sub : ∀ k, k ∣ a*b → k.totient ≤ (d*(d-1)) :=
      fun k hk => (Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd hk)).trans ht
    exact h.mul_dvd_of_dvd_of_dvd
      (ia (by omega) (sub a (dvd_mul_right _ _)))
      (ib (by omega) (sub b (dvd_mul_left _ _)))

theorem Qpos (d : ℕ) : 0 < Q d := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1

theorem least {d n : ℕ} :
    Q d ∣ n ↔ ∀ j : ℕ, 0 < j → j.totient ≤ d*(d-1) → j ∣ n := by
  constructor
  · exact fun dvd _ pos bound => dvd_trans (orderDvd pos bound) dvd
  · intro h
    refine Finset.lcm_dvd ?_
    intro j hj
    obtain ⟨mem,ht⟩ := Finset.mem_filter.mp hj
    exact h j (Finset.mem_Icc.mp mem).1 ht

theorem Qdvd {r d : ℕ} (h : r ≤ d) : Q r ∣ Q d := by
  apply least.mpr
  intro j hj bound
  exact orderDvd hj (bound.trans (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)))

theorem QdvdM (d : ℕ) : Q d ∣ WG.Power.M d := by
  have small : d*(d-1) ≤ d.factorial := by
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.factorial_succ,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial d)
  exact least.mpr fun _ hj bound => WG.Power.orderDvd hj (bound.trans small)

section
open Polynomial IntermediateField

theorem separate {d : ℕ} {E : Type} [Field E] [a : Algebra ℚ E]
    (A : Matrix (Fin d) (Fin d) ℚ) {x y : E}
    (hx : Polynomial.aeval x A.charpoly = 0) (hy : Polynomial.aeval y A.charpoly = 0)
    {m : ℕ} (hm : 0 < m) (eq : x^m = y^m) : x^(Q d) = y^(Q d) := by
  by_cases h : x = y
  · rw [h]
  have ny : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at eq
    exact h (eq_zero_of_pow_eq_zero eq)
  have hz : IsOfFinOrder (x/y) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    rw [div_pow,eq, div_self (pow_ne_zero _ ny)]
  have deg := WG.Power.twoRoots A.charpoly_monic hx hy h
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at deg
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let std : Algebra ℚ E := by clear hx hy deg a; infer_instance
  have min : (minpoly ℚ (x/y)).natDegree = (orderOf (x/y)).totient := by
    rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf (x/y)) hz.orderOf_pos,
      natDegree_cyclotomic]
  rw [Subsingleton.elim a std] at deg
  have bound : (orderOf (x/y)).totient ≤ d*(d-1) := min ▸ deg
  have power := orderOf_dvd_iff_pow_eq_one.mp (orderDvd hz.orderOf_pos bound)
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ny)] at power
  exact power

theorem separateLe {r d : ℕ} (h : r ≤ d) {E : Type} [Field E] [Algebra ℚ E]
    (A : Matrix (Fin r) (Fin r) ℚ) {x y : E}
    (hx : Polynomial.aeval x A.charpoly = 0) (hy : Polynomial.aeval y A.charpoly = 0)
    {m : ℕ} (hm : 0 < m) (eq : x^m = y^m) : x^(Q d) = y^(Q d) := by
  obtain ⟨k,hk⟩ := Qdvd h
  rw [hk,pow_mul,pow_mul,separate A hx hy hm eq]

end

section
open Module WG.Step WG.Law WG.Hull
open WG.Power (coordinateSwaps inSpan fromMatrix)
variable {G : Type} [Group G] {d : ℕ}

theorem groupSwaps (ρ : G →* Square ℚ d) (inj : Function.Injective ρ)
    {D : Subgroup G} (vg : Group.IsVirtuallyNilpotent D)
    {x y : G} (hx : x ∈ D) (hy : y ∈ D) :
    (swaps (· * ·) d (x^Q d) (y^Q d)).1 =
      (swaps (· * ·) d (x^Q d) (y^Q d)).2 := by
  let L := AlgebraicClosure ℚ
  obtain ⟨T,faith,entries⟩ := WG.Spectrum.liftRep (E := L) ρ inj
  have dim : finrank L (Fin d → L) ≤ d := by simp
  apply coordinateSwaps T faith vg dim _ hx hy
  intro z _ m hm
  have inv : Function.Injective (T z) := by
    intro u v eq
    have h := congrArg (T z⁻¹) eq
    change (T z⁻¹ * T z) u = (T z⁻¹ * T z) v at h
    rw [← map_mul,inv_mul_cancel,map_one] at h
    exact h
  apply inSpan (T z) inv hm (Qpos d)
  intro a b ha hb eq
  exact separate (ρ z) (fromMatrix _ (T z) (entries z) ha)
    (fromMatrix _ (T z) (entries z) hb) hm eq

end

open WG.Statement WG.Rail WG.MathBridge WG.Linear WG.Law WG.MatrixRank
open WG.Power (positiveSelection rationalFG swapMap powMap powNat fixedSteps)
variable {s d : ℕ}

theorem localSwaps (A : Fin s → Mat ℚ d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField ℚ)) A)
    (p : Mat ℚ d) (hp : mm (mathField ℚ) p p = p)
    {x y : Mat ℚ d} (hx : member (mm (mathField ℚ)) A x)
    (hy : member (mm (mathField ℚ)) A y)
    (ux : UnitAt (mm (mathField ℚ)) p x) (uy : UnitAt (mm (mathField ℚ)) p y) :
    let op := mm (mathField ℚ) (d := d)
    let k := Q d - 1
    (swaps op d (WG.Law.pow op x k) (WG.Law.pow op y k)).1 =
    (swaps op d (WG.Law.pow op x k) (WG.Law.pow op y k)).2 := by
  intro op k
  let F := mathField ℚ
  let U := {z // UnitAt op p z}
  let g := unitGroup op (mm_assoc F) p hp
  let _ : Group U := asGroup g
  let a : U := ⟨x,ux⟩
  let b : U := ⟨y,uy⟩
  let c : Fin 2 → U := fun i => if i = 0 then a else b
  let P : U → Prop := fun z => member op A z.val
  have closed : ∀ u v, P u → P v → P (g.m u v) :=
    fun _ _ h l => member_mul (mm_assoc F) h l
  have no : NoFreeOn g P :=
    freeReflect (g := g) (fun z : U => z.val) (fun _ _ => rfl)
      (fun _ _ h => Subtype.ext h) (fun _ h => h) nf
  have all : ∀ i, P (c i) := by
    intro i
    unfold c
    split
    · exact hx
    · exact hy
  have no2 : NoFreePair (· * ·) c := positiveSelection closed no c all
  obtain ⟨f,one,hom,inj⟩ := cornerRep F p hp
  let ρ : U →* Matrix (Fin d) (Fin d) ℚ := {
    toFun := f
    map_one' := one.trans (unitMat_eq_one ℚ d)
    map_mul' := fun i j => (hom i j).trans (mm_eq_mul _ _) }
  have faith : Function.Injective ρ := fun _ _ h => inj _ _ h
  have vn := WG.Forward.finiteCase ℚ rationalFG d hd U ρ faith 2 c no2
  have ha : a ∈ Subgroup.closure (Set.range c) :=
    Subgroup.subset_closure ⟨0,by simp [c]⟩
  have hb : b ∈ Subgroup.closure (Set.range c) :=
    Subgroup.subset_closure ⟨1,by simp [c]⟩
  have eq := groupSwaps ρ faith vn ha hb
  let j : U → Mat ℚ d := Subtype.val
  have mul : ∀ u v : U, j (u*v) = op (j u) (j v) := fun _ _ => rfl
  have he := swapMap (a := (· * ·)) (b := op) j mul d
    (WG.Law.pow (· * ·) a k) (WG.Law.pow (· * ·) b k)
  rw [powMap (a := (· * ·)) (b := op) j mul,powMap (a := (· * ·)) (b := op) j mul,
    powNat,powNat,show k+1 = Q d from Nat.sub_add_cancel (Qpos d)] at he
  exact (congrArg Prod.fst he).symm.trans ((congrArg j eq).trans (congrArg Prod.snd he))

theorem rationalLaw (A : Fin s → Mat ℚ d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField ℚ)) A) :
    ∀ x y, member (mm (mathField ℚ)) A x → member (mm (mathField ℚ)) A y →
      (law (mm (mathField ℚ)) d (Q d - 1) d x y).1 =
      (law (mm (mathField ℚ)) d (Q d - 1) d x y).2 := by
  let F := mathField ℚ
  apply fixedSteps (mm_assoc F) (data F d) hd
  intro x y hx hy _ cube sand
  obtain ⟨p,hp,_,_,first,second⟩ := sandwiches (matrixStable F d) cube sand
  exact localSwaps A hd nf p hp
    (member_mul (mm_assoc F) (member_mul (mm_assoc F) hx hx) hx)
    (member_mul (mm_assoc F) (member_mul (mm_assoc F) hx hy) hx) first second

#check Q
#check Qpos
#check rationalLaw
#print axioms Q
#print axioms Qpos
#print axioms orderDvd
#print axioms least
#print axioms Qdvd
#print axioms QdvdM
#print axioms separate
#print axioms separateLe
#print axioms groupSwaps
#print axioms localSwaps
#print axioms rationalLaw
end ShortLaw
