import Once
import LiftBudget
import AllDimensions

namespace FastLaw
open WG.Law WG.Power WG.Fixed
variable {d s : ℕ}

def pair (d : ℕ) : List Bool × List Bool :=
  pairLaw (· ++ ·) d (B d - 1) [false] [true]

theorem pair_spec (d : ℕ) :
    (pair d).1 ≠ [] ∧ (pair d).2 ≠ [] ∧ (pair d).1 ≠ (pair d).2 ∧
      (pair d).1.length = L d ∧ (pair d).2.length = L d := by
  have h := pairInfo d (B d - 1)
  dsimp only at h
  rw [Nat.sub_add_cancel (Bpos d)] at h
  exact h

def Holds (A : Fin s → Mat ℚ d) (u v : List Bool) : Prop :=
  ∀ p : Bool → Mat ℚ d, (∀ i, p i ∈ Subsemigroup.closure (Set.range A)) →
    (u.map p).prod = (v.map p).prod

theorem realize (p : Bool → Mat ℚ d) :
    ((pair d).1.map p).prod = ((pair d).2.map p).prod ↔
    (pairLaw (· * ·) d (B d - 1) (p false) (p true)).1 =
      (pairLaw (· * ·) d (B d - 1) (p false) (p true)).2 := by
  let ev := fun w : List Bool => (w.map p).prod
  have hom : ∀ u v, ev (u++v) = ev u * ev v := by simp [ev]
  have e := evalPairLaw (m := (· * ·)) ev hom d (B d - 1) [false] [true]
  rw [show ev [false] = p false by simp [ev],show ev [true] = p true by simp [ev]] at e
  rw [← e,pair]
  rfl

def exhaustive (A : Fin s → Mat ℚ d) : Bool :=
  check A (pair d).1 (pair d).2 (N d)

theorem exhaustive_iff (A : Fin s → Mat ℚ d) :
    exhaustive A = true ↔ Holds A (pair d).1 (pair d).2 := by
  obtain ⟨_,_,_,a,b⟩ := pair_spec d
  rw [exhaustive,check_iff]
  exact (wordTest A _ _ a.le b.le).symm

def basisList (A : Fin s → Mat ℚ d) : List (Mat ℚ d) :=
  WG.Greedy.select A (L d) WG.Power.belongs

def verdict (A : Fin s → Mat ℚ d) : Bool :=
  let ys := basisList A
  ys.all (fun x => ys.all (fun y =>
    let z := pairLaw (· * ·) d (B d - 1) x y
    entriesEqual z.1 z.2))

theorem verdict_iff (A : Fin s → Mat ℚ d) :
    verdict A = true ↔ Holds A (pair d).1 (pair d).2 := by
  obtain ⟨_,_,_,a,b⟩ := pair_spec d
  let q := fun (x y : Mat ℚ d) (t : Bool) => if t then y else x
  have rep := WG.Greedy.selectTest A (L d) WG.Power.belongs WG.Power.belongs_iff
    (pair d).1 (pair d).2 a.le b.le
  apply Iff.trans _ rep.symm
  simp only [verdict,basisList,List.all_eq_true,entriesEqual_iff]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  exact (realize (q x y)).symm

end FastLaw

namespace FastLaw
open WG.Power WG.Fixed WG.Statement WG.MathBridge WG.Public Filter
open scoped ENNReal
variable {d s : ℕ}

theorem fixed_iff (A : Fin s → WG.Fixed.Mat ℚ d) (hd : 0 < d) :
    Holds A (pair d).1 (pair d).2 ↔ ¬ WG.Public.Free A := by
  constructor
  · intro h
    obtain ⟨a,b,ne,_⟩ := pair_spec d
    have l : WG.Public.Law A := ⟨_,_,a,b,ne,h⟩
    exact (free_iff A).mp (identity_noFree ((law_iff A).mpr l))
  · intro nf p hp
    apply (realize p).mpr
    have n := (free_iff A).mpr nf
    have x := (generated A _).mpr (hp false)
    have y := (generated A _).mpr (hp true)
    have r := FastLaw.rationalFinal A hd
    rw [WG.RealTwo.ordinaryMul] at r
    exact r n _ _ x y

def Slow (A : Fin s → WG.Fixed.Mat ℚ d) : Prop :=
  limsup (fun n : ℕ => ((ball A n).ncard : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop ≤ 1

theorem testGrowth (A : Fin s → WG.Fixed.Mat ℚ d) (hd : 0 < d) (hs : 0 < s) :
    verdict A = true ↔ Slow A :=
  (verdict_iff A).trans ((fixed_iff A hd).trans (WG.Public.matrix A hd hs).1.symm)

theorem testFree (A : Fin s → WG.Fixed.Mat ℚ d) (hd : 0 < d) :
    verdict A = false ↔ WG.Public.Free A := by
  rw [← Bool.not_eq_true,verdict_iff,fixed_iff A hd,not_not]

theorem bothChecks (A : Fin s → WG.Fixed.Mat ℚ d) : verdict A = exhaustive A := by
  exact Bool.eq_iff_iff.mpr ((verdict_iff A).trans (exhaustive_iff A).symm)

theorem basisBound (A : Fin s → WG.Fixed.Mat ℚ d) :
    (basisList A).length ≤ N d ∧
    (∀ X ∈ basisList A, X ∈ short A (N d)) ∧ (basisList A).length^2 ≤ (N d)^2 := by
  obtain ⟨h,l,_⟩ := WG.Greedy.selected A (L d) belongs belongs_iff
  exact ⟨h,l,Nat.pow_le_pow_left h _⟩

/-- The pair of distinct words is quantified before the alphabet and the generators. -/
def TheoremC : Prop :=
  ∀ d : ℕ, 0 < d → ∃ u v : List Bool,
    u ≠ [] ∧ v ≠ [] ∧ u ≠ v ∧ u.length = L d ∧ v.length = L d ∧
      ∀ s : ℕ, 0 < s → ∀ A : Fin s → Matrix (Fin d) (Fin d) ℚ,
        (Holds A u v ↔ Slow A) ∧ (Holds A u v ↔ ¬ WG.Public.Free A) ∧
        (verdict A = true ↔ Holds A u v) ∧ (verdict A = false ↔ WG.Public.Free A) ∧
        (basisList A).length ≤ N d

theorem theoremC : TheoremC := by
  intro d hd
  obtain ⟨a,b,ne,la,lb⟩ := pair_spec d
  refine ⟨_,_,a,b,ne,la,lb,?_⟩
  intro s hs A
  exact ⟨(verdict_iff A).symm.trans (testGrowth A hd hs),fixed_iff A hd,verdict_iff A,
    testFree A hd,(basisBound A).1⟩

theorem common (d : ℕ) (hd : 0 < d) : Constants.Common ℚ d (pair d).1 (pair d).2 := by
  intro s hs A slow
  exact (fixed_iff A hd).mpr (((WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd hs).1).mp slow)

theorem power_length (d : ℕ) : 2^(4*d) ≤ L d := by
  unfold L
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (B_lower d)))
  rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open LawBound in
theorem shortest {d : ℕ} (hd : 2 ≤ d) :
    ∃ n : ℕ, IsLeast (ShortLaw.lengths d) n ∧
      2 * (∑ i ∈ orders d, i.totient * depth d i) + 4 * (d-1) ≤ n ∧
      d^4 ≤ 10^20 * n * (Nat.log 2 d + 1) ∧ n ≤ L d ∧ L d ≤ 2^(6*d-1) := by
  classical
  obtain ⟨a,b,ne,la,lb⟩ := pair_spec d
  have up : L d ∈ ShortLaw.lengths d := ⟨_,_,a,b,ne,common d (by omega),la,lb⟩
  have he : ∃ n, n ∈ ShortLaw.lengths d := ⟨_,up⟩
  have best : IsLeast (ShortLaw.lengths d) (Nat.find he) :=
    ⟨Nat.find_spec he,fun _ hx => Nat.find_min' he hx⟩
  refine ⟨_,best,?_,?_,best.2 up,L_tight d (by omega)⟩
  · obtain ⟨u,v,_,_,h,law,eq,_⟩ := best.1
    exact (charZero_length hd law h).1.trans_eq eq
  · obtain ⟨u,v,_,_,h,law,eq,_⟩ := best.1
    rw [← eq]
    exact quartic_dimension hd law h

#print TheoremC
#check shortest
#print axioms pair_spec
#print axioms realize
#print axioms verdict_iff
#print axioms fixed_iff
#print axioms testGrowth
#print axioms testFree
#print axioms bothChecks
#print axioms basisBound
#print axioms theoremC
#print axioms common
#print axioms power_length
#print axioms shortest
end FastLaw
