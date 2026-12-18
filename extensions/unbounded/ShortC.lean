import ShortPower

namespace ShortLaw
open WG.Law WG.Power WG.Fixed
variable {d s : ℕ}

def L (d : ℕ) : ℕ := (3 * Q d * 2^d)^d
def N (d : ℕ) : ℕ := bound d (L d)
def pair (d : ℕ) : List Bool × List Bool :=
  law (· ++ ·) d (Q d - 1) d [false] [true]

theorem pairInfo (d : ℕ) :
    (pair d).1 ≠ [] ∧ (pair d).2 ≠ [] ∧ (pair d).1 ≠ (pair d).2 ∧
      (pair d).1.length = L d ∧ (pair d).2.length = L d := by
  have dis := syntaxDistinct d (Q d - 1)
  have pos := Qpos d
  have len := WG.Uniform.lawLength d d (Q d - 1) [false] [true] rfl
  rw [Nat.sub_add_cancel pos,show [false].length = 1 from rfl,mul_one] at len
  exact ⟨dis.2.2.1,dis.2.2.2,dis.2.1,len⟩

def Holds (A : Fin s → Mat ℚ d) (u v : List Bool) : Prop :=
  ∀ p : Bool → Mat ℚ d, (∀ i, p i ∈ Subsemigroup.closure (Set.range A)) →
    (u.map p).prod = (v.map p).prod

theorem realize (p : Bool → Mat ℚ d) :
    ((pair d).1.map p).prod = ((pair d).2.map p).prod ↔
    (law (· * ·) d (Q d - 1) d (p false) (p true)).1 =
      (law (· * ·) d (Q d - 1) d (p false) (p true)).2 := by
  let ev := fun w : List Bool => (w.map p).prod
  have hom : ∀ u v, ev (u++v) = ev u * ev v := by simp [ev]
  have e := evalLaw (m := (· * ·)) ev hom d (Q d - 1) d [false] [true]
  rw [show ev [false] = p false by simp [ev],show ev [true] = p true by simp [ev]] at e
  rw [← e,pair]
  rfl

def exhaustive (A : Fin s → Mat ℚ d) : Bool :=
  check A (pair d).1 (pair d).2 (N d)

theorem exhaustive_iff (A : Fin s → Mat ℚ d) :
    exhaustive A = true ↔ Holds A (pair d).1 (pair d).2 := by
  obtain ⟨_,_,_,a,b⟩ := pairInfo d
  rw [exhaustive,check_iff]
  exact (wordTest A _ _ a.le b.le).symm

def basisList (A : Fin s → Mat ℚ d) : List (Mat ℚ d) :=
  WG.Greedy.select A (L d) WG.Power.belongs

def verdict (A : Fin s → Mat ℚ d) : Bool :=
  let B := basisList A
  B.all (fun x => B.all (fun y =>
    let z := law (· * ·) d (Q d - 1) d x y
    entriesEqual z.1 z.2))

theorem verdict_iff (A : Fin s → Mat ℚ d) :
    verdict A = true ↔ Holds A (pair d).1 (pair d).2 := by
  obtain ⟨_,_,_,a,b⟩ := pairInfo d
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

end ShortLaw

namespace ShortLaw
open WG.Power WG.Fixed WG.Statement WG.MathBridge WG.Public Filter
open scoped ENNReal
variable {d s : ℕ}

theorem fixed_iff (A : Fin s → WG.Fixed.Mat ℚ d) (hd : 0 < d) :
    Holds A (pair d).1 (pair d).2 ↔ ¬ WG.Public.Free A := by
  constructor
  · intro h
    obtain ⟨a,b,ne,_⟩ := pairInfo d
    have l : WG.Public.Law A := ⟨_,_,a,b,ne,h⟩
    exact (free_iff A).mp (identity_noFree ((law_iff A).mpr l))
  · intro nf p hp
    apply (realize p).mpr
    have n := (free_iff A).mpr nf
    have x := (generated A _).mpr (hp false)
    have y := (generated A _).mpr (hp true)
    have r := ShortLaw.rationalLaw A hd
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
  obtain ⟨a,b,ne,la,lb⟩ := pairInfo d
  refine ⟨_,_,a,b,ne,la,lb,?_⟩
  intro s hs A
  exact ⟨(verdict_iff A).symm.trans (testGrowth A hd hs),fixed_iff A hd,verdict_iff A,
    testFree A hd,(basisBound A).1⟩

theorem common (d : ℕ) (hd : 0 < d) : Constants.Common ℚ d (pair d).1 (pair d).2 := by
  intro s hs A slow
  exact (fixed_iff A hd).mpr (((WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd hs).1).mp slow)

theorem shorter (d : ℕ) : L d ≤ WG.Uniform.L d := by
  unfold L WG.Uniform.L
  rw [compactM_eq]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_of_dvd (Mpos d) (QdvdM d)))) _

#check TheoremC
#check common
#print axioms pairInfo
#print axioms realize
#print axioms verdict_iff
#print axioms fixed_iff
#print axioms testGrowth
#print axioms testFree
#print axioms bothChecks
#print axioms basisBound
#print axioms theoremC
#print axioms common
#print axioms shorter
end ShortLaw
