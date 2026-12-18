import HomBasis
import Table
import HomTransfer
import BiDegree

namespace FastLaw.Hom
open Module WG.Height

variable {d s m : ℕ}
def degree (d : ℕ) := 3 * (L d / 4)
def capacity (d : ℕ) := bound d (degree d)

theorem degree_bound (d : ℕ) : degree d ≤ L d := by unfold degree; omega

theorem cap_le (d : ℕ) : capacity d ≤ N d := by
  unfold capacity bound N WG.Fixed.bound
  have a := degree_bound d
  apply le_trans (Nat.choose_le_choose (degree d) (Nat.sub_le (d*d+degree d) 1))
  rw [Nat.add_comm (d*d) (degree d),Nat.add_comm (d*d) (L d),Nat.choose_symm_add,Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (by omega)

theorem counts (hd : 0 < d) : ∀ b,
    (pair d).1.count b = (pair d).2.count b ∧
    0 < (pair d).1.count b ∧ (pair d).1.count b ≤ degree d := by
  obtain ⟨a,b,c,e,p,q,_⟩ := pair_bidegree d hd
  intro bit
  unfold degree
  cases bit <;> omega

def reject (m : ℕ) (B : List (Mat ℚ d)) (X : Mat ℚ d) : Bool :=
  let Z := numerator X
  let f := fun i => numerator (B.get i)
  decide ((Bareiss.table (fun u v => gramEntry u v m) f Z).answer = 0)

theorem reject_iff (m : ℕ) (B : List (Mat ℚ d)) (X : Mat ℚ d)
    (h : B.length ≤ finrank ℚ (pool m B)) : reject m B X = true ↔ lift m X ∈ pool m B := by
  have hi := (clear_independent m B.get).mpr ((pool_independent B m).mpr h)
  have verdict := Bareiss.table_verdict m (fun i => numerator (B.get i)) (numerator X) hi
  rw [cons_num X B] at verdict
  have eq := verdict.trans ((clear_independent m (X::B).get).trans (push_iff B X h))
  simp only [reject,decide_eq_true_eq]
  exact not_iff_not.mp eq

def basis (A : Fin s → Mat ℚ d) :=
  select A (degree d) (reject (degree d))

theorem basis_spec (A : Fin s → Mat ℚ d) : Complete A (degree d) (basis A) :=
  selected A _ _ (reject_iff _)

theorem representatives (A : Fin s → Mat ℚ d) :
    (basis A).length ≤ capacity d ∧ capacity d ≤ N d ∧
      ∀ X ∈ basis A, X ∈ short A (N d) :=
  ⟨(basis_spec A).1,cap_le d,fun X h => longer A ((basis_spec A).2.1 X h) (cap_le d)⟩

def checkBasis (d : ℕ) (B : List (Mat ℚ d)) : Bool :=
  B.all (fun x => B.all (fun y =>
    let z := pairLaw (· * ·) d (FastLaw.B d - 1) x y
    WG.Power.entriesEqual z.1 z.2))

def answer (A : Fin s → Mat ℚ d) : Bool := checkBasis d (basis A)

theorem answer_equiv (A : Fin s → Mat ℚ d) (hd : 0 < d) :
    answer A = true ↔ Holds A (pair d).1 (pair d).2 := by
  have complete := basis_spec A
  have sub : {x | x ∈ basis A} ⊆ Subsemigroup.closure (Set.range A) :=
    fun _ hx => shortMem A _ (complete.2.1 _ hx)
  rw [all_pairs complete.2.2 sub _ _ (counts hd)]
  simp only [answer,checkBasis,List.all_eq_true,WG.Power.entriesEqual_iff,Set.mem_ofPred_eq]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  exact (realize (fun b => if b then y else x)).symm

theorem homogeneous (A : Fin s → Mat ℚ d) (hd : 0 < d) (hs : 0 < s) :
    (answer A = true ↔ Slow A) ∧ (answer A = false ↔ WG.Public.Free A) ∧
      (basis A).length ≤ capacity d ∧ capacity d ≤ 2^(6*d^3) := by
  have eq := Bool.eq_iff_iff.mpr ((answer_equiv A hd).trans (verdict_iff A).symm)
  rw [eq]
  exact ⟨testGrowth A hd hs,testFree A hd,(basis_spec A).1,(cap_le d).trans (N_tight d hd)⟩

#check homogeneous
#print axioms cap_le
#print axioms counts
#print axioms reject_iff
#print axioms representatives
#print axioms answer_equiv
#print axioms homogeneous
end FastLaw.Hom
