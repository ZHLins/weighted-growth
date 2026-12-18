import SharpPower
import QuadStable

namespace FastLaw
section
open Module WG.Step WG.Law WG.Hull
open WG.Power (coordinateSwaps inSpan fromMatrix)
variable {G : Type} [Group G] {d : ℕ}

theorem groupSwaps (ρ : G →* Square ℚ d) (inj : Function.Injective ρ)
    {D : Subgroup G} (vg : Group.IsVirtuallyNilpotent D)
    {x y : G} (hx : x ∈ D) (hy : y ∈ D) :
    (swaps (· * ·) d (x^B d) (y^B d)).1 =
      (swaps (· * ·) d (x^B d) (y^B d)).2 := by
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
  apply inSpan (T z) inv hm (Bpos d)
  intro a b ha hb eq
  exact period_B d (ρ z) a b (fromMatrix _ (T z) (entries z) ha)
    (fromMatrix _ (T z) (entries z) hb) m hm eq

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
    let k := B d - 1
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
    powNat,powNat,show k+1 = B d from Nat.sub_add_cancel (Bpos d)] at he
  exact (congrArg Prod.fst he).symm.trans ((congrArg j eq).trans (congrArg Prod.snd he))

theorem rationalFinal (A : Fin s → Mat ℚ d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField ℚ)) A) :
    ∀ x y, member (mm (mathField ℚ)) A x → member (mm (mathField ℚ)) A y →
      (pairLaw (mm (mathField ℚ)) d (B d - 1) x y).1 =
      (pairLaw (mm (mathField ℚ)) d (B d - 1) x y).2 :=
  general A hd nf _ (localSwaps A hd nf)

#check rationalFinal
#print axioms groupSwaps
#print axioms localSwaps
#print axioms rationalFinal
end FastLaw
