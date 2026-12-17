import WeightedGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace WG.Sparse
noncomputable section
open scoped Classical

def peak : ℕ → ℕ
  | 0 => 4
  | i+1 => peak i * peak i

theorem large (i : ℕ) : i+4 ≤ peak i := by
  induction i with
  | zero => exact le_rfl
  | succ i h => rw [peak]; nlinarith

theorem increasing : StrictMono peak := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [peak]
  have := large i
  nlinarith

def Peak (k : ℕ) := ∃ i, k = peak i
def slots (k : ℕ) := if Peak k then k else 1
def options (k : ℕ) := if Peak k then 2^k else 1

def X := {x : ℕ × ℕ × ℕ // 0 < x.1 ∧ x.2.1 < slots x.1 ∧ x.2.2 < options x.1}
abbrev G := Multiplicative (X →₀ ℤ)
def letter (x : X) : G := Multiplicative.ofAdd (Finsupp.single x 1)
def wt (x : X) := x.val.1
def letters (n : ℕ) : Set X := {x | wt x ≤ n}
def ball (n : ℕ) : Set G :=
  {x | ∃ w : List X, w ≠ [] ∧ (w.map wt).sum ≤ n ∧ (w.map letter).prod = x}
def F (n : ℕ) := (letters n).ncard
def g (n : ℕ) := (ball n).ncard

theorem into_box (n k : ℕ) (pk : 0 < k) (h : ∀ j ≤ n, Peak j → j ≤ k) :
    (letters n).Finite ∧ F n ≤ n * (k * 2^k) := by
  have bounds (x : letters n) : x.val.val.2.1 < k ∧ x.val.val.2.2 < 2^k := by
    obtain ⟨_,a,b⟩ := x.val.property
    by_cases p : Peak x.val.val.1
    · rw [slots,ite_eq_left p] at a
      rw [options,ite_eq_left p] at b
      have u := h _ x.property p
      exact ⟨a.trans_le u,b.trans_le (Nat.pow_le_pow_right (by decide) u)⟩
    · rw [slots,ite_eq_right p] at a
      rw [options,ite_eq_right p] at b
      exact ⟨a.trans_le pk,b.trans_le (Nat.two_pow_pos _)⟩
  let f : letters n → Fin n × Fin k × Fin (2^k) :=
    fun x => (⟨x.val.val.1 - 1,by
      have u := x.val.property.1
      have v : x.val.val.1 ≤ n := x.property
      omega⟩,⟨_,(bounds x).1⟩,⟨_,(bounds x).2⟩)
  have inj : Function.Injective f := by
    intro a b e
    have eq := congrArg (fun x => x.1.val) e
    change a.val.val.1 - 1 = b.val.val.1 - 1 at eq
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext (congrArg (fun x => x.2.1.val) e)
      (congrArg (fun x => x.2.2.val) e))
    have := a.val.property.1
    have := b.val.property.1
    omega
  refine ⟨Finite.of_injective f inj,?_⟩
  have c := Nat.card_le_card_of_injective f inj
  rw [Nat.card_coe_set_eq,Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,Nat.card_fin] at c
  exact c

theorem finite_letters (n : ℕ) : (letters n).Finite :=
  (into_box n (n+1) (by omega) (fun _ h _ => by omega)).1

theorem trough (i : ℕ) :
    F (peak (i+1) - 1) ≤ 2^(4 * peak i) := by
  let k := peak i
  have h := large i
  have b : F (peak (i+1) - 1) ≤ (peak (i+1)-1) * (k * 2^k) := by
    apply (into_box _ _ (by unfold k; omega) ?_).2
    rintro _ le ⟨j,rfl⟩
    apply increasing.monotone
    by_contra! e
    have := increasing.monotone (show i+1 ≤ j by omega)
    have := large (i+1)
    omega
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  apply b.trans
  calc
    _ ≤ (2^k * 2^k) * (2^k * 2^k) :=
      Nat.mul_le_mul ((Nat.sub_le _ _).trans (Nat.mul_le_mul hk hk)) (Nat.mul_le_mul_right _ hk)
    _ = 2^(4 * peak i) := by rw [mul_comm 4, pow_mul]; change _ = (2^k)^4; ring
theorem finite_ball (n : ℕ) : (ball n).Finite := by
  have pos : ∀ x : X, 1 ≤ wt x := fun x => x.property.1
  have fin := finite_letters
  let S := fun j : ℕ => {z : G | ∃ w : List X, (w.map wt).sum ≤ j ∧ (w.map letter).prod = z}
  have step (j : ℕ) : (S j).Finite := by
    induction j with
    | zero =>
      apply (Set.finite_singleton (1 : G)).subset
      rintro _ ⟨w,h,rfl⟩
      cases w with
      | nil => rfl
      | cons x w => simp only [List.map_cons,List.sum_cons] at h; have := pos x; omega
    | succ j ih =>
      apply ((((fin (j+1)).prod ih).image (fun p : X × G => letter p.1 * p.2)).insert 1).subset
      rintro _ ⟨w,h,rfl⟩
      cases w with
      | nil => exact Set.mem_insert _ _
      | cons x w =>
        simp only [List.map_cons,List.sum_cons] at h
        have := pos x
        exact Set.mem_insert_of_mem _ ⟨(x,(w.map letter).prod),⟨show wt x ≤ j+1 by omega,
          ⟨w,by omega,rfl⟩⟩,rfl⟩
  apply (step n).subset
  rintro _ ⟨w,_,h,e⟩
  exact ⟨w,h,e⟩

theorem detect (w : List X) (x : X) :
    0 ≤ ((w.map letter).prod.toAdd x) ∧ (0 < ((w.map letter).prod.toAdd x) ↔ x ∈ w) := by
  induction w with
  | nil => change 0 ≤ (0:ℤ) ∧ (0 < (0:ℤ) ↔ x ∈ ([] : List X)); simp
  | cons a w ih =>
    change 0 ≤ (Finsupp.single a (1 : ℤ)) x + ((w.map letter).prod.toAdd x) ∧
      (0 < (Finsupp.single a (1 : ℤ)) x + ((w.map letter).prod.toAdd x) ↔ x ∈ a::w)
    rw [Finsupp.single_apply,List.mem_cons]
    by_cases e : a = x
    · rw [ite_eq_left e]
      have base := ih.1
      exact ⟨by omega,fun _ => Or.inl e.symm,fun _ => by omega⟩
    · rw [ite_eq_right e,zero_add,or_iff_right (Ne.symm e)]
      exact ih

theorem rich (k t n : ℕ) (p : Peak k) (ht : 0 < t) (hk : t ≤ k) (h : t*k ≤ n) :
    2^(k*t) ≤ g n := by
  let tag : (Fin t → Fin (2^k)) → Fin t → X :=
    fun f i => ⟨(k,i.val,(f i).val),by
      change 0 < k ∧ i.val < slots k ∧ (f i).val < options k
      rw [slots,ite_eq_left p,options,ite_eq_left p]
      exact ⟨ht.trans_le hk,i.isLt.trans_le hk,(f i).isLt⟩⟩
  let v := fun f => ((List.ofFn (tag f)).map letter).prod
  have inj : Function.Injective v := by
    intro f g e
    funext i
    have b : 0 < (v f).toAdd (tag f i) :=
      (detect _ _).2.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [e] at b
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp ((detect (List.ofFn (tag g)) _).2.mp b)
    have ej : j = i := Fin.ext (congrArg (fun x : X => x.val.2.1) hj)
    subst j
    exact Fin.ext (congrArg (fun x : X => x.val.2.2) hj.symm)
  have b : Set.range v ⊆ ball n := by
    rintro _ ⟨f,rfl⟩
    refine ⟨List.ofFn (tag f),?_,?_,rfl⟩
    · intro nil
      have := congrArg List.length nil
      rw [List.length_ofFn,List.length_nil] at this
      omega
    · rw [List.map_ofFn]
      change (List.ofFn (fun _ : Fin t => k)).sum ≤ n
      rw [List.ofFn_const,List.sum_replicate_nat]
      exact h
  have z := Set.ncard_le_ncard b (finite_ball n)
  rw [Set.ncard_range_of_injective inj,Nat.card_fun,Nat.card_fin,Nat.card_fin,← pow_mul] at z
  exact z

theorem span (n : ℕ) (hn : 4 ≤ n) : ∃ k, Peak k ∧ 0 < k ∧ k ≤ n ∧ n < k*k := by
  have h : ∃ i, n < peak i := ⟨n,by have := large n; omega⟩
  have lt := Nat.find_spec h
  have lo : ∀ i, i < Nat.find h → peak i ≤ n :=
    fun i hi => le_of_not_gt (Nat.find_min h hi)
  generalize Nat.find h = j at lt lo
  cases j with
  | zero => rw [peak] at lt; omega
  | succ i =>
    rw [peak] at lt
    exact ⟨peak i,⟨i,rfl⟩,by have := large i; omega,lo i (Nat.lt_succ_self i),lt⟩

theorem exponential (n : ℕ) (hn : 4 ≤ n) : 2^n ≤ g n ^ 2 := by
  obtain ⟨k,p,hk,kn,nn⟩ := span n hn
  let t := n / k
  have pos : 1 ≤ t := Nat.div_pos kn hk
  have le : t ≤ k := Nat.div_le_of_le_mul nn.le
  have b : n ≤ k*t*2 := by
    have a : n < k*(t+1) := Nat.lt_mul_div_succ n hk
    have e := Nat.mul_le_mul_left k pos
    rw [mul_one] at e
    rw [mul_add,mul_one] at a
    omega
  calc
    _ ≤ 2^(k*t*2) := Nat.pow_le_pow_right (by decide) b
    _ = (2^(k*t))^2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (rich k t n p pos le (Nat.div_mul_le_self n k)) _

theorem log_lower (n : ℕ) (hn : 4 ≤ n) : (n:ℝ)/4 ≤ Real.log (g n : ℝ) := by
  have b : (2:ℝ)^n ≤ (g n : ℝ)^2 := by exact_mod_cast exponential n hn
  have a := Real.log_le_log (by positivity) b
  rw [Real.log_pow,Real.log_pow] at a
  norm_num at a
  have l := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at l
  have l' : (1:ℝ)/2 ≤ Real.log 2 := by norm_num at l; linarith
  linarith [mul_le_mul_of_nonneg_left l' (Nat.cast_nonneg (α := ℝ) n)]

theorem weak_input (c : ℝ) (hc : 1 < c) (N : ℕ) : ∃ n ≥ N, (F n : ℝ) < c^n := by
  have cp : 0 < c := by linarith
  have lc := Real.log_pos hc
  obtain ⟨j,hj⟩ := exists_nat_gt (8 * Real.log 2 / Real.log c)
  let i := max j N
  let k := peak i
  let n := peak (i+1) - 1
  have a : i+4 ≤ k := large i
  have b : n + 1 = k*k := by
    have u := large (i+1)
    unfold n
    rw [Nat.sub_add_cancel (by omega : 1 ≤ peak (i+1)),peak]
  have kj : j ≤ k := by have := le_max_left j N; unfold i at a; omega
  have kn : k ≤ n := by nlinarith
  have kt : k*k ≤ 2*n := by omega
  have Nn : N ≤ n := by have := le_max_right j N; unfold i at a; omega
  refine ⟨n,Nn,?_⟩
  have s : (F n : ℝ) ≤ (2:ℝ)^(4*k) := by exact_mod_cast trough i
  apply s.trans_lt
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  have z : 8 * Real.log 2 < (k:ℝ)*Real.log c :=
    (div_lt_iff₀ lc).mp (hj.trans_le (by exact_mod_cast kj))
  have kk : 0 < (k:ℝ) := Nat.cast_pos.mpr (by omega)
  have kn' : (k:ℝ)*k ≤ 2*(n:ℝ) := by exact_mod_cast kt
  linarith [mul_lt_mul_of_pos_left z kk, mul_le_mul_of_nonneg_right kn' lc.le]

theorem injective_letter : Function.Injective letter := by
  intro x y h
  have p : 0 < (([x].map letter).prod.toAdd x) := (detect [x] x).2.mpr (by simp)
  have eq : ([x].map letter).prod = ([y].map letter).prod := by simp [h]
  rw [eq] at p
  simpa using (detect [y] x).2.mp p

theorem single_at_other (k : ℕ) (hk : 0 < k) (p : ¬ Peak k) :
    ∃! x : X, wt x = k := by
  have s : slots k = 1 := ite_eq_right p
  have o : options k = 1 := ite_eq_right p
  refine ⟨⟨(k,0,0),hk,show 0 < slots k by omega,show 0 < options k by omega⟩, rfl, ?_⟩
  intro x e
  change x.val.1 = k at e
  obtain ⟨_,u,v⟩ := x.property
  rw [e,s] at u
  rw [e,o] at v
  apply Subtype.ext
  exact Prod.ext e (Prod.ext (show x.val.2.1 = 0 by omega) (show x.val.2.2 = 0 by omega))


theorem layer_count (k : ℕ) (hk : 0 < k) (p : Peak k) :
    {x : X | wt x = k}.ncard = k * 2^k := by
  let mk : Fin k × Fin (2^k) → X := fun y => ⟨(k,y.1,y.2),by
    change 0 < k ∧ y.1.val < slots k ∧ y.2.val < options k
    rw [slots,ite_eq_left p,options,ite_eq_left p]
    exact ⟨hk,y.1.isLt,y.2.isLt⟩⟩
  have inj : Function.Injective mk := by
    intro a b h
    exact Prod.ext (Fin.ext (congrArg (fun x : X => x.val.2.1) h))
      (Fin.ext (congrArg (fun x : X => x.val.2.2) h))
  have eq : {x : X | wt x = k} = Set.range mk := by
    ext x
    constructor
    · intro h
      change x.val.1 = k at h
      obtain ⟨_,u,v⟩ := x.property
      rw [h,slots,ite_eq_left p] at u
      rw [h,options,ite_eq_left p] at v
      exact ⟨(⟨_,u⟩,⟨_,v⟩),Subtype.ext (Prod.ext h.symm rfl)⟩
    · rintro ⟨a,rfl⟩
      rfl
  rw [eq,Set.ncard_range_of_injective inj,Nat.card_prod,Nat.card_fin,Nat.card_fin]

theorem lower_base :
    ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 4 ≤ n → c^n ≤ (g n : ℝ) := by
  refine ⟨Real.exp (1/4),Real.one_lt_exp_iff.mpr (by norm_num),?_⟩
  intro n hn
  have h : 0 < g n := by
    by_contra! h
    have e := exponential n hn
    rw [Nat.eq_zero_of_le_zero h] at e
    simp at e
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_exp]
  linarith [log_lower n hn]

/-- A free abelian group with a positive integral cost function. At k = 4,
16, 256, ... there are k slots of 2^k letters each. At all intervening
costs there is exactly one letter. -/
theorem example23 :
    Function.Injective letter ∧ (∀ x : X, 1 ≤ wt x) ∧
    (∀ k, 0 < k → ¬ Peak k → ∃! x : X, wt x = k) ∧
    (∀ k, 0 < k → Peak k → {x : X | wt x = k}.ncard = k * 2^k) ∧
    (∀ n, (letters n).Finite ∧ (ball n).Finite) ∧
    (∀ i, F (peak (i+1) - 1) ≤ 2^(4 * peak i)) ∧
    (∀ c : ℝ, 1 < c → ∀ N : ℕ, ∃ n ≥ N, (F n : ℝ) < c^n) ∧
    (∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 4 ≤ n → c^n ≤ (g n : ℝ)) ∧
    (∀ n : ℕ, 4 ≤ n → 2^n ≤ g n ^ 2) ∧
    (∀ n : ℕ, 4 ≤ n → (n:ℝ)/4 ≤ Real.log (g n : ℝ)) :=
  ⟨injective_letter,fun x => x.property.1,single_at_other,layer_count,
    fun n => ⟨finite_letters n,finite_ball n⟩,trough,weak_input,lower_base,exponential,log_lower⟩

end
end WG.Sparse
#print axioms WG.Sparse.rich
#print axioms WG.Sparse.weak_input
#print axioms WG.Sparse.example23
#check WG.Sparse.example23

namespace WG.LocalTree
open SemidirectProduct
noncomputable section

abbrev C := Multiplicative (ZMod 2)
def toggle : C := Multiplicative.ofAdd (1 : ZMod 2)

theorem dichotomy (x : C) : x = 1 ∨ x = toggle := by
  revert x
  decide

theorem card_c : Nat.card C = 2 :=
  (Nat.card_congr Multiplicative.ofAdd.symm).trans (Nat.card_zmod 2)

def act (H : Type) [Group H] : C →* MulAut (H × H) where
  toFun i := if i = 1 then 1 else MulEquiv.prodComm
  map_one' := ite_eq_left rfl
  map_mul' x y := by
    rcases dichotomy x with rfl | rfl <;> rcases dichotomy y with rfl | rfl <;>
      simp [show toggle * toggle = 1 by decide, show toggle ≠ 1 by decide]
    ext z <;> rfl

abbrev Layer (H : Type) [Group H] := SemidirectProduct (H × H) C (act H)
def lift (H : Type) [Group H] : H →* Layer H :=
  inl.comp (MonoidHom.inl H H)
def step (H : Type) [Group H] : Layer H := inr toggle

theorem fork {H : Type} [Group H] (x y : H) :
    (lift H x * step H * lift H y).left = (x,y) := by
  have h : act H toggle = MulEquiv.prodComm := by
    change (if toggle = 1 then (1 : MulAut (H × H)) else MulEquiv.prodComm) = _
    exact ite_eq_right (by decide)
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  change ((x,1) * act H 1 (1,1)) * act H (1*toggle) (y,1) = (x,y)
  rw [one_mul, map_one, h]
  change ((x,1) * (1,1)) * (1,y) = (x,y)
  exact Prod.ext (by simp) (by simp)

structure Stage where
  carrier : Type
  grp : Group carrier
  fin : Finite carrier
  card : ∃ k : ℕ, Nat.card carrier = 2 ^ k

attribute [instance] Stage.grp Stage.fin

def start : Stage where
  carrier := C
  grp := inferInstance
  fin := inferInstance
  card := ⟨1,card_c⟩

def succStage (s : Stage) : Stage where
  carrier := Layer s.carrier
  grp := inferInstance
  fin := Finite.of_equiv _ equivProd.symm
  card := by
    obtain ⟨k,hk⟩ := s.card
    refine ⟨k+k+1,?_⟩
    rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, hk, card_c, pow_succ, pow_add]

def stage : ℕ → Stage
  | 0 => start
  | n+1 => succStage (stage n)
abbrev W (n : ℕ) := (stage n).carrier

def rise (n : ℕ) : W n →* W (n+1) := lift (W n)
def root : (n : ℕ) → W n
  | 0 => toggle
  | n+1 => step (W n)

abbrev Tower := (n : ℕ) → W n

def tailAt (m : ℕ) : Subgroup Tower where
  carrier := { x | ∀ n, m ≤ n → x (n+1) = rise n (x n) }
  one_mem' := fun n _ => (map_one (rise n)).symm
  mul_mem' {a b} ha hb n hn := by
    change a (n+1) * b (n+1) = rise n (a n * b n)
    rw [ha n hn,hb n hn,map_mul]
  inv_mem' {a} ha n hn := by
    change (a (n+1))⁻¹ = rise n (a n)⁻¹
    rw [ha n hn,map_inv]

theorem tail_mono {m n : ℕ} (h : m ≤ n) : tailAt m ≤ tailAt n :=
  fun _ a j b => a j (h.trans b)

def unionGroup : Subgroup Tower where
  carrier := { x | ∃ m, x ∈ tailAt m }
  one_mem' := ⟨0,(tailAt 0).one_mem⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨m,a⟩ := hx
    obtain ⟨n,b⟩ := hy
    exact ⟨max m n, (tailAt _).mul_mem (tail_mono (le_max_left _ _) a)
      (tail_mono (le_max_right _ _) b)⟩
  inv_mem' {x} hx := by
    obtain ⟨m,a⟩ := hx
    exact ⟨m,(tailAt m).inv_mem a⟩

abbrev G := ↥unionGroup

def ev (i : ℕ) : G →* W i := (Pi.evalMonoidHom W i).comp unionGroup.subtype

def cutoff (x : G) : ℕ := Classical.choose (show ∃ m, x.val ∈ tailAt m from x.property)

theorem at_cutoff (x : G) : x.val ∈ tailAt (cutoff x) :=
  Classical.choose_spec (show ∃ m, x.val ∈ tailAt m from x.property)

theorem uniform_cutoff (H : Subgroup G) (fg : H.FG) :
    ∃ m, ∀ x : H, x.val.val ∈ tailAt m := by
  obtain ⟨S, rfl, fin⟩ := H.fg_iff.mp fg
  obtain ⟨m,hm⟩ := (fin.image cutoff).bddAbove
  have le : Subgroup.closure S ≤ (tailAt m).comap unionGroup.subtype := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact tail_mono (hm (Set.mem_image_of_mem cutoff hx)) (at_cutoff x)
  exact ⟨m,fun x => le x.property⟩

theorem equal_on_tail {m : ℕ} {x y : Tower} (hx : x ∈ tailAt m) (hy : y ∈ tailAt m)
    (h : ∀ i ≤ m, x i = y i) : x = y := by
  funext n
  induction n with
  | zero => exact h _ (Nat.zero_le _)
  | succ n ih =>
    by_cases hn : m ≤ n
    · rw [hx n hn,hy n hn,ih]
    · exact h _ (by omega)

theorem locally_two (H : Subgroup G) (fg : H.FG) :
    Finite H ∧ IsPGroup 2 H ∧ Group.IsNilpotent H := by
  obtain ⟨m,hm⟩ := uniform_cutoff H fg
  let f : H →* ((i : Fin (m+1)) → W i) := MonoidHom.pi fun i => (ev i).comp H.subtype
  have fi : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    apply equal_on_tail (hm x) (hm y)
    intro i hi
    exact congrFun e (⟨i,Nat.lt_succ_of_le hi⟩ : Fin (m+1))
  let _ : Finite H := Finite.of_injective f fi
  have hp : IsPGroup 2 ((i : Fin (m+1)) → W i) := by
    have c : ∀ i : Fin (m+1), ∃ k : ℕ, Nat.card (W i) = 2 ^ k := fun i => (stage i).card
    choose k hk using c
    apply IsPGroup.of_card (n := ∑ i, k i)
    rw [Nat.card_pi]
    simp_rw [hk]
    exact Finset.prod_pow_eq_pow_sum _ k 2
  have p := hp.of_injective f fi
  exact ⟨inferInstance,p,p.isNilpotent⟩

def series (i : ℕ) : Tower
  | 0 => if i = 0 then root 0 else 1
  | n+1 => if i = n+1 then root (n+1) else rise n (series i n)

theorem series_succ {i n : ℕ} (h : i ≤ n) :
    series i (n+1) = rise n (series i n) := by
  rw [series, ite_eq_right (by omega)]

def letter (i : ℕ) : G := ⟨series i,i,fun _ h => series_succ h⟩

theorem top (i : ℕ) : ev i (letter i) = root i := by
  change series i i = _
  cases i <;> simp [series]

theorem below {i n : ℕ} (h : n < i) : ev n (letter i) = 1 := by
  change series i n = 1
  induction n with
  | zero => exact ite_eq_right (by omega)
  | succ n ih =>
    rw [series,ite_eq_right (by omega),ih (by omega),map_one]

theorem root_ne (n : ℕ) : root n ≠ 1 := by
  cases n with
  | zero => exact (show toggle ≠ 1 by decide)
  | succ n =>
    intro h
    have e := congrArg (@SemidirectProduct.right (W n × W n) C _ _ (act (W n))) h
    exact (show toggle ≠ 1 by decide) e

theorem distinct {i j : ℕ} (h : i < j) : letter i ≠ letter j := by
  intro he
  have e := congrArg (ev i) he
  rw [top,below h] at e
  exact root_ne _ e

theorem injective_letter : Function.Injective letter := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct h e).elim
  · exact h
  · exact (distinct h e.symm).elim

/-- A binary tree of height m labels its leaves by bits. -/
def Tree : ℕ → Type
  | 0 => Bool
  | n+1 => Tree n × Tree n

theorem tree_count (n : ℕ) : Nat.card (Tree n) = 2^(2^n) := by
  induction n with
  | zero => change Nat.card Bool = 2^(2^0); simp
  | succ n ih =>
    rw [Tree, Nat.card_prod, ih, pow_succ 2 n, mul_two, pow_add]

def encode : (n : ℕ) → Tree n → List ℕ
  | 0, t => if (show Bool from t) then [0] else []
  | n+1, t => encode n t.1 ++ (n+1) :: encode n t.2

def maxCost : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * maxCost n + (n+2)

theorem cost_formula (n : ℕ) : maxCost n + n + 3 = 4 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [maxCost,pow_succ]
    omega

theorem cost_bound (n : ℕ) (t : Tree n) :
    ((encode n t).map Nat.succ).sum ≤ maxCost n := by
  induction n with
  | zero =>
    change Bool at t
    cases t <;> decide
  | succ n ih =>
    rw [encode,List.map_append,List.sum_append,List.map_cons,List.sum_cons,maxCost]
    have a := ih t.1
    have b := ih t.2
    omega

theorem encode_positive (n : ℕ) (t : Tree (n+1)) : encode (n+1) t ≠ [] := by
  simp [encode]

theorem encode_le (n : ℕ) (t : Tree n) : ∀ i ∈ encode n t, i ≤ n := by
  induction n with
  | zero =>
    change Bool at t
    cases t <;> simp [encode]
  | succ n ih =>
    intro i hi
    rw [encode,List.mem_append,List.mem_cons] at hi
    rcases hi with h|h|h
    · exact Nat.le_succ_of_le (ih t.1 i h)
    · exact h.le
    · exact Nat.le_succ_of_le (ih t.2 i h)

def value (w : List ℕ) : G := (w.map letter).prod

theorem next_value (n : ℕ) (t : Tree n) :
    ev (n+1) (value (encode n t)) = rise n (ev n (value (encode n t))) := by
  unfold value
  rw [map_list_prod,map_list_prod,map_list_prod,List.map_map,List.map_map,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun i hi => series_succ (encode_le n t i hi)

def observe (n : ℕ) (t : Tree n) : W n := ev n (value (encode n t))

theorem recover (n : ℕ) (t : Tree (n+1)) :
    (show Layer (W n) from observe (n+1) t).left = (observe n t.1,observe n t.2) := by
  have h : value (encode (n+1) t) = value (encode n t.1) * (letter (n+1) * value (encode n t.2)) := by
    simp [encode,value]
  unfold observe
  rw [h,map_mul,map_mul,top,next_value,next_value,← mul_assoc]
  exact fork _ _

theorem read_bits (n : ℕ) : Function.Injective (observe n) := by
  induction n with
  | zero =>
    intro x y
    change Bool at x y
    cases x <;> cases y <;> simp [observe,encode,value,top,root_ne,Ne.symm (root_ne _)] <;> rfl
  | succ n ih =>
    intro x y h
    have p : (observe n x.1,observe n x.2) = (observe n y.1,observe n y.2) := by
      rw [← recover,← recover,h]
    exact Prod.ext (ih (congrArg Prod.fst p)) (ih (congrArg Prod.snd p))

theorem encode_injective (n : ℕ) : Function.Injective (fun t => value (encode n t)) :=
  fun _ _ e => read_bits n (congrArg (ev n) e)

/-- The alphabet is ℕ. Each occurrence of letter i costs i+1. -/
def letters (n : ℕ) : Set ℕ := {i | i.succ ≤ n}
def ball (n : ℕ) : Set G :=
  {x | ∃ w : List ℕ, w ≠ [] ∧ (w.map Nat.succ).sum ≤ n ∧ (w.map letter).prod = x}
def g (n : ℕ) := (ball n).ncard

theorem letter_count (n : ℕ) : (letters n).Finite ∧ (letters n).ncard = n := by
  have e : letters n = ↑(Finset.range n) := by
    ext x
    simp only [letters,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_range]
    omega
  rw [e]
  refine ⟨Finset.finite_toSet _,?_⟩
  rw [Set.ncard_coe_finset,Finset.card_range]

theorem finite_ball (n : ℕ) : (ball n).Finite := by
  let s := letter '' letters n
  let H := Subgroup.closure s
  have fg : H.FG := H.fg_iff.mpr ⟨s,rfl,(letter_count n).1.image letter⟩
  have fh : (H : Set G).Finite := (locally_two H fg).1
  refine fh.subset ?_
  rintro _ ⟨w,ne,small,rfl⟩
  clear fg fh ne
  induction w with
  | nil => exact H.one_mem
  | cons i w ih =>
    rw [List.map_cons,List.sum_cons] at small
    refine H.mul_mem ?_ (ih (by omega))
    exact Subgroup.subset_closure ⟨i,show i.succ ≤ n by omega,rfl⟩

theorem many (n m : ℕ) (hm : 0 < m) (budget : maxCost m ≤ n) : 2^(2^m) ≤ g n := by
  rw [← tree_count m,← Set.ncard_range_of_injective (encode_injective m)]
  apply Set.ncard_le_ncard _ (finite_ball n)
  rintro _ ⟨t,rfl⟩
  have hn : encode m t ≠ [] := by
    cases m with
    | zero => contradiction
    | succ k => exact encode_positive k t
  exact ⟨encode m t,hn,(cost_bound m t).trans budget,rfl⟩

theorem cost_large (m : ℕ) : m < maxCost m := by
  cases m with
  | zero => exact Nat.zero_lt_one
  | succ m => rw [maxCost]; omega

theorem strong (m : ℕ) (hm : 0 < m) : 2 ^ maxCost m ≤ g (maxCost m) ^ 4 := by
  calc
    _ ≤ 2 ^ (2^m * 4) := Nat.pow_le_pow_right (by decide) (by have := cost_formula m; omega)
    _ = (2^(2^m))^4 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (many _ m hm le_rfl) _

theorem exponential (n : ℕ) (hn : 4 ≤ n) : 2^n ≤ g n ^ 8 := by
  have h : ∃ k, n < maxCost k := ⟨n,cost_large n⟩
  have lt := Nat.find_spec h
  have span : ∀ i, i < Nat.find h → maxCost i ≤ n :=
    fun i hi => le_of_not_gt (Nat.find_min h hi)
  generalize Nat.find h = k at lt span
  cases k with
  | zero => simp [maxCost] at lt; omega
  | succ m =>
    have hm : 0 < m := by
      cases m with
      | zero => simp [maxCost] at lt; omega
      | succ => exact Nat.succ_pos _
    have lim : n ≤ 2^m * 8 := by
      have f := cost_formula (m+1)
      rw [pow_succ] at f
      omega
    calc
      _ ≤ 2 ^ (2^m * 8) := Nat.pow_le_pow_right (by decide) lim
      _ = (2^(2^m))^8 := pow_mul _ _ _
      _ ≤ _ := Nat.pow_le_pow_left (many n m hm (span m (Nat.lt_succ_self _))) _

open Filter
open scoped ENNReal

theorem log_lower {m n k : ℕ} (h : 2^n ≤ m^k) :
    (n:ℝ) * Real.log 2 ≤ (k:ℝ) * Real.log (m:ℝ) := by
  have h' : (2:ℝ)^n ≤ (m:ℝ)^k := by exact_mod_cast h
  rw [← Real.log_pow,← Real.log_pow]
  exact Real.log_le_log (by positivity) h'

theorem log_everywhere (n : ℕ) (h : 4 ≤ n) :
    n * Real.log 2 / 8 ≤ Real.log (g n : ℝ) := by
  have x := log_lower (exponential n h)
  norm_num at x
  linarith

def upperRate (f : ℕ → ℕ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ => ENNReal.ofReal (Real.log ((f n : ℝ)+1) / (n:ℝ))) Filter.atTop

theorem log_rate : ENNReal.ofReal (Real.log 2 / 4) ≤ upperRate g := by
  unfold upperRate
  rw [Filter.le_limsup_iff]
  intro y hy
  rw [Filter.frequently_atTop]
  intro m
  let n := maxCost (m+1)
  have hn : m+1 < n := cost_large _
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨n,by omega,lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal ?_)⟩
  apply (div_le_div_iff₀ (by norm_num : (0:ℝ) < 4) hn').mpr
  have h : 2 ^ n ≤ g n ^ 4 := strong (m+1) (by omega)
  have gh : 0 < g n := Nat.pos_of_ne_zero (by intro c; rw [c] at h; simp at h)
  have u := log_lower h
  norm_num at u
  have v : Real.log (g n : ℝ) ≤ Real.log ((g n : ℝ)+1) :=
    Real.log_le_log (by positivity) (by linarith)
  linarith

theorem linear_rate : upperRate (fun n => n) = 0 := by
  apply le_antisymm _ bot_le
  unfold upperRate
  rw [Filter.limsup_le_iff]
  intro y hy
  obtain ⟨r,_,pos,yr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  have rp := ENNReal.ofReal_pos.mp pos
  let t := r / 2
  have tp : 0 < t := by unfold t; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((t-1-Real.log t)/t)
  rw [Filter.eventually_atTop]
  refine ⟨N+1,fun n hn => lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) yr⟩
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have nt : t - 1 - Real.log t < (n:ℝ)*t :=
    (div_lt_iff₀ tp).mp (hN.trans_le (by exact_mod_cast (show N ≤ n by omega)))
  have ap : 0 < (n:ℝ)+1 := by positivity
  have a := Real.log_le_sub_one_of_pos (mul_pos tp ap)
  rw [Real.log_mul tp.ne' ap.ne'] at a
  apply (div_le_iff₀ np).mpr
  have b : (n:ℝ)*r = 2*((n:ℝ)*t) := by unfold t; ring
  linarith

/-- The input has one new letter at each positive cost. Every finitely
generated subgroup is a finite 2-group. The output violates both growth
conventions, with the stronger estimate along the specified subsequence. -/
theorem example24 :
    (∀ H : Subgroup G, H.FG → Finite H ∧ IsPGroup 2 H ∧ Group.IsNilpotent H) ∧
    Function.Injective letter ∧
    (∀ n, (letters n).Finite ∧ (letters n).ncard = n) ∧
    upperRate (fun n => (letters n).ncard) = 0 ∧
    (∀ n, (ball n).Finite) ∧
    (∀ m, 0 < m → 2 ^ (2^m) ≤ g (maxCost m)) ∧
    (∀ n : ℕ, 4 ≤ n → n * Real.log 2 / 8 ≤ Real.log (g n : ℝ)) ∧
    0 < ENNReal.ofReal (Real.log 2 / 4) ∧
    ENNReal.ofReal (Real.log 2 / 4) ≤ upperRate g := by
  refine ⟨locally_two, injective_letter, letter_count, ?_, finite_ball,
    fun m hm => many _ m hm le_rfl, log_everywhere, ?_, log_rate⟩
  · simp_rw [fun n => (letter_count n).2]
    exact linear_rate
  · exact ENNReal.ofReal_pos.mpr (div_pos (Real.log_pos (by norm_num)) (by norm_num))

end
end WG.LocalTree
#print axioms WG.LocalTree.locally_two
#print axioms WG.LocalTree.read_bits
#print axioms WG.LocalTree.exponential
#print axioms WG.LocalTree.log_rate
#print axioms WG.LocalTree.example24
#check WG.LocalTree.example24

noncomputable section

namespace WG.Width
open Matrix
variable {K : Type*} [Field K] {V : Type*} {d r n : ℕ}
open scoped Classical

/-- Ordered minor coordinates for the exterior power of the standard basis. -/
def basis (K : Type*) [Field K] (r d : ℕ) :
    Module.Basis (Fin r ↪o Fin d) K ↥(⋀[K]^r (Fin d → K)) :=
  (Module.Basis.exteriorPower r (Pi.basisFun K (Fin d))).reindex
    Set.powersetCard.ofFinEmbEquiv.symm

theorem basis_apply (i : Fin r ↪o Fin d) :
    basis K r d i = exteriorPower.ιMulti K r (Pi.basisFun K (Fin d) ∘ i) := by
  rw [basis, Module.Basis.reindex_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    Equiv.symm_symm, Equiv.symm_apply_apply]

def compound (r : ℕ) (A : Matrix (Fin n) (Fin d) K) :
    Matrix (Fin r ↪o Fin n) (Fin r ↪o Fin d) K :=
  LinearMap.toMatrix (basis K r d) (basis K r n) (exteriorPower.map r A.toLin')

theorem compound_apply (A : Matrix (Fin n) (Fin d) K) (i : Fin r ↪o Fin n) (j : Fin r ↪o Fin d) :
    compound r A i j = (A.submatrix i j).det := by
  rw [compound, LinearMap.toMatrix_apply, basis_apply, exteriorPower.map_apply_ιMulti, basis,
    Module.Basis.repr_reindex_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [← Matrix.det_transpose (A.submatrix i j)]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Function.comp_apply, Matrix.toLin'_apply,
    Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

theorem cauchyBinet (A : Matrix (Fin r) (Fin d) K) (B : Matrix (Fin d) (Fin r) K) :
    (A * B).det = ∑ i : Fin r ↪o Fin d, (A.submatrix id i).det * (B.submatrix i id).det := by
  have comp : compound r (A * B) = compound r A * compound r B := by
    unfold compound
    rw [Matrix.toLin'_mul, exteriorPower.map_comp, LinearMap.toMatrix_comp _ (basis K r d)]
  let e := (OrderIso.refl (Fin r)).toOrderEmbedding
  have h := congrArg (fun M => M e e) comp
  simp only [Matrix.mul_apply, compound_apply] at h
  exact h

theorem cardIndices : Fintype.card (Fin r ↪o Fin d) = Nat.choose d r := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr Set.powersetCard.ofFinEmbEquiv,
    Set.powersetCard.card, Nat.card_fin]

/-- The table of edge determinants has a factorization through all ordered
r-minors, even for a graph with infinitely many vertices. -/
theorem width {I : Type*} [Fintype I]
    (A : I → Matrix (Fin r) (Fin d) K) (B : I → Matrix (Fin d) (Fin r) K) :
    (Matrix.of fun i j => (A i * B j).det).rank ≤ Nat.choose d r := by
  let P := Matrix.of fun i (u : Fin r ↪o Fin d) => ((A i).submatrix id u).det
  let Q := Matrix.of fun (u : Fin r ↪o Fin d) j => ((B j).submatrix u id).det
  have tab : Matrix.of (fun i j => (A i * B j).det) = P * Q := by
    ext i j
    rw [Matrix.mul_apply]
    exact cauchyBinet (A i) (B j)
  rw [tab, ← cardIndices]
  exact (Matrix.rank_mul_le_left P Q).trans (Matrix.rank_le_card_width P)

def Edge (R : V → Matrix (Fin r) (Fin d) K) (L : V → Matrix (Fin d) (Fin r) K)
    (a b : V) : Prop := (R a * L b).det ≠ 0

variable (R : V → Matrix (Fin r) (Fin d) K) (L : V → Matrix (Fin d) (Fin r) K)

theorem triangle {I : Type*} [Fintype I] [LinearOrder I] (a b : I → V)
    (hit : ∀ i, Edge R L (a i) (b i))
    (miss : ∀ i j, j < i → ¬ Edge R L (a i) (b j)) :
    Fintype.card I ≤ Nat.choose d r := by
  let M := Matrix.of fun i j => (R (a i) * L (b j)).det
  have up : M.IsUpperTriangular := by
    intro i j hj
    exact Classical.byContradiction (miss i j hj)
  have ne : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular up]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hit i
  have h := Matrix.rank_mul_le_left M M⁻¹
  rw [Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr ne), Matrix.rank_one] at h
  exact h.trans (width (R ∘ a) (L ∘ b))

abbrev Reach (E : V → V → Prop) := Relation.ReflTransGen E

def component (E : V → V → Prop) (x : V) : Set V := {y | Reach E x y ∧ Reach E y x}

theorem same {x y : V} (h : Reach (Edge R L) x y) (k : Reach (Edge R L) y x) :
    component (Edge R L) x = component (Edge R L) y := by
  ext z
  exact ⟨fun e => ⟨k.trans e.1, e.2.trans h⟩, fun e => ⟨h.trans e.1, e.2.trans k⟩⟩

def crossings (E : V → V → Prop) (f : ℕ → V) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun j => component E (f j) ≠ component E (f (j+1))

theorem along {f : ℕ → V} (h : ∀ j < n, Edge R L (f j) (f (j+1))) {i j : ℕ}
    (lo : i ≤ j) (hi : j ≤ n) : Reach (Edge R L) (f i) (f j) := by
  induction j, lo using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact (ih (by omega)).tail (h j hi)

/-- Count all crossings in a path with vertices f 0 through f n. -/
theorem path (f : ℕ → V) (n : ℕ) (h : ∀ j < n, Edge R L (f j) (f (j+1))) :
    (crossings (Edge R L) f n).card ≤ 2 * Nat.choose d r := by
  let s := crossings (Edge R L) f n
  let q := Nat.choose d r
  change s.card ≤ 2*q
  by_contra bad
  let atIdx : Fin s.card ↪o ℕ := s.orderEmbOfFin rfl
  have mem (i : Fin s.card) : atIdx i < n ∧
      component (Edge R L) (f (atIdx i)) ≠ component (Edge R L) (f (atIdx i+1)) := by
    have hit := Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl i)
    exact ⟨Finset.mem_range.mp hit.1,hit.2⟩
  let skip := fun i : Fin (q+1) => (⟨2 * i.val,by omega⟩ : Fin s.card)
  let a := fun i => f (atIdx (skip i))
  let b := fun i => f (atIdx (skip i)+1)
  have diag (i) : Edge R L (a i) (b i) := h _ (mem (skip i)).1
  have lower (i j) (lt : j < i) : ¬ Edge R L (a i) (b j) := by
    intro back
    let m := (⟨2 * j.val + 1,by omega⟩ : Fin s.card)
    have jm : atIdx (skip j) < atIdx m :=
      atIdx.strictMono (show 2 * j.val < 2 * j.val + 1 by omega)
    have mi : atIdx m < atIdx (skip i) :=
      atIdx.strictMono (show 2 * j.val + 1 < 2 * i.val by omega)
    have endLt := (mem (skip i)).1
    have left : Reach (Edge R L) (b j) (f (atIdx m)) := along R L h jm (by omega)
    have right : Reach (Edge R L) (f (atIdx m+1)) (a i) := along R L h mi endLt.le
    exact (mem m).2 (same R L (.single (h _ (mem m).1)) ((right.tail back).trans left))
  have res := triangle R L a b diag lower
  rw [Fintype.card_fin] at res
  exact Nat.not_succ_le_self q res

/-- A cyclic component contains a vertex on a positive closed walk. -/
def cyclic (E : V → V → Prop) : Set (Set V) :=
  {s | ∃ x, Relation.TransGen E x x ∧ s = component E x}

theorem firstEdge {x z : V} (h : Relation.TransGen (Edge R L) x z) :
    ∃ y, Edge R L x y ∧ Reach (Edge R L) y z := by
  induction h with
  | single hx => exact ⟨_,hx,.refl⟩
  | tail _ e ih =>
    obtain ⟨y,hy,hz⟩ := ih
    exact ⟨y,hy,hz.tail e⟩

/-- For each chosen component use the first edge of a cycle. Order the
components by the number of selected predecessors, breaking ties arbitrarily. -/
theorem selected {I : Type*} [Fintype I] (c : I ↪ cyclic (Edge R L)) :
    Fintype.card I ≤ Nat.choose d r := by
  have edges (i : I) : ∃ x y, Edge R L x y ∧ Reach (Edge R L) y x ∧ (c i).val = component (Edge R L) x := by
    obtain ⟨x,hx,eq⟩ := (c i).property
    obtain ⟨y,e,h⟩ := firstEdge R L hx
    exact ⟨x,y,e,h,eq⟩
  choose a b hit ret comp using edges
  let pred := fun i => Finset.univ.filter (fun j => Reach (Edge R L) (a j) (a i))
  have inc (i j) (ne : i ≠ j) (edge : Edge R L (a i) (b j)) :
      (pred i).card < (pred j).card := by
    have fwd : Reach (Edge R L) (a i) (a j) := .head edge (ret j)
    have sub : pred i ⊆ pred j := by
      intro k hk
      obtain ⟨m,h⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨m,h.trans fwd⟩
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset sub).mpr
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl⟩, ?_⟩
    intro back
    apply ne
    apply c.injective
    apply Subtype.ext
    exact (comp i).trans ((same R L fwd (Finset.mem_filter.mp back).2).trans (comp j).symm)
  let key := fun i : I => toLex ((pred i).card, Fintype.equivFin I i)
  have inj : Function.Injective key := by
    intro i j e
    exact (Fintype.equivFin I).injective (congrArg (fun u => (ofLex u).2) e)
  let : LinearOrder I := LinearOrder.lift' key inj
  apply triangle R L a b hit
  intro i j h edge
  have lt : (pred i).card < (pred j).card := inc i j (Ne.symm (ne_of_lt h)) edge
  exact (not_lt_of_ge (le_of_lt h)) (show key i < key j from Prod.Lex.lt_iff.mpr (.inl lt))

theorem components :
    (cyclic (Edge R L)).Finite ∧ (cyclic (Edge R L)).ncard ≤ Nat.choose d r := by
  have fin : (cyclic (Edge R L)).Finite := by
    by_contra bad
    have h := selected R L ((Fin.valEmbedding (n := Nat.choose d r+1)).trans
      (Set.Infinite.natEmbedding _ bad))
    rw [Fintype.card_fin] at h
    exact Nat.not_succ_le_self _ h
  refine ⟨fin,?_⟩
  let := fin.fintype
  have lim := selected R L (Function.Embedding.refl (cyclic (Edge R L)))
  rw [Fintype.card_eq_nat_card] at lim
  exact lim

theorem lemma51 :
    (∀ (f : ℕ → V) (n : ℕ), (∀ j < n, Edge R L (f j) (f (j+1))) →
      (crossings (Edge R L) f n).card ≤ 2 * Nat.choose d r) ∧
    (cyclic (Edge R L)).Finite ∧ (cyclic (Edge R L)).ncard ≤ Nat.choose d r :=
  ⟨path R L, components R L⟩

/-- A rank factorization obtained from a basis of the range. -/
theorem factor (A : Matrix (Fin d) (Fin d) K) (h : A.rank = r) :
    ∃ P : Matrix (Fin d) (Fin r) K, ∃ Q : Matrix (Fin r) (Fin d) K,
      A = P * Q ∧ Function.Injective P.toLin' ∧ Function.Surjective Q.toLin' := by
  let f := A.mulVecLin
  let e := (Module.finBasisOfFinrankEq K (LinearMap.range f) h).equivFun
  let p := (LinearMap.range f).subtype.comp e.symm.toLinearMap
  let q := e.toLinearMap.comp f.rangeRestrict
  refine ⟨LinearMap.toMatrix' p, LinearMap.toMatrix' q, ?_, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro z
    change f z = (e.symm (e (f.rangeRestrict z))).val
    rw [e.symm_apply_apply]
    rfl
  · rw [Matrix.toLin'_toMatrix']
    exact (LinearMap.range f).subtype_injective.comp e.symm.injective
  · rw [Matrix.toLin'_toMatrix']
    exact e.surjective.comp (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict f))

theorem middle (P : Matrix (Fin d) (Fin r) K) (D : Matrix (Fin r) (Fin r) K)
    (Q : Matrix (Fin r) (Fin d) K)
    (hp : Function.Injective P.toLin') (hq : Function.Surjective Q.toLin') :
    (P * (D * Q)).rank = r ↔ D.det ≠ 0 := by
  have full : (P * (D * Q)).rank ≤ D.rank :=
    (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h
    rw [h] at full
    change Function.Surjective D.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi, Fintype.card_fin]
    change D.rank = r
    exact Nat.le_antisymm (by simpa only [Fintype.card_fin] using D.rank_le_card_width) full
  · intro hd
    have surj : Function.Surjective (D * Q).mulVecLin := by
      rw [Matrix.mulVecLin_mul]
      exact hd.comp hq
    have inj : Function.Injective P.mulVecLin := hp
    rw [Matrix.rank, Matrix.mulVecLin_mul,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj),
      LinearMap.finrank_range_of_inj inj, Module.finrank_pi, Fintype.card_fin]

theorem representation (X : V → Matrix (Fin d) (Fin d) K) (h : ∀ i, (X i).rank = r) :
    ∃ R : V → Matrix (Fin r) (Fin d) K, ∃ L : V → Matrix (Fin d) (Fin r) K,
      (fun i j => (X i * X j).rank = r) = Edge R L := by
  choose P Q split inj surj using fun i => factor (X i) (h i)
  refine ⟨Q,P,?_⟩
  funext i j
  apply propext
  change (X i * X j).rank = r ↔ (Q i * P j).det ≠ 0
  rw [split i, split j, Matrix.mul_assoc, ← Matrix.mul_assoc (Q i)]
  exact middle _ _ _ (inj i) (surj j)

/-- The rank-product formulation for an arbitrary family of rank-r matrices.
The type of vertices may be infinite. In particular one can use as vertices
all rank-r elements of a subsemigroup. -/
theorem matrix (X : V → Matrix (Fin d) (Fin d) K) (h : ∀ i, (X i).rank = r) :
    let E := fun i j => (X i * X j).rank = r
    (∀ (f : ℕ → V) (n : ℕ), (∀ j < n, E (f j) (f (j+1))) →
      (crossings E f n).card ≤ 2 * Nat.choose d r) ∧
    (cyclic E).Finite ∧ (cyclic E).ncard ≤ Nat.choose d r := by
  obtain ⟨R,L,e⟩ := representation X h
  rw [e]
  exact lemma51 R L

end WG.Width

end

#print WG.Width.crossings
#print WG.Width.component
#print WG.Width.Reach
#print WG.Width.cyclic
#check WG.Width.cauchyBinet
#check WG.Width.lemma51
#check WG.Width.matrix
#print axioms WG.Width.cauchyBinet
#print axioms WG.Width.width
#print axioms WG.Width.path
#print axioms WG.Width.components
#print axioms WG.Width.lemma51
#print axioms WG.Width.representation
#print axioms WG.Width.matrix

namespace WG.FGWord
open Polynomial IntermediateField Module WG.Spectrum

/-- Constants in a purely transcendental field extension. -/
theorem constants {ι F K : Type} [Field F] [Field K] [Algebra F K]
    {t : ι → K} (ht : AlgebraicIndependent F t) :
    ∀ y : ↥(IntermediateField.adjoin F (Set.range t)), IsIntegral F y →
      y ∈ Set.range (algebraMap F (IntermediateField.adjoin F (Set.range t))) := by
  intro y iy
  let B := algebraicClosure F K
  let z : B := ⟨y.val,mem_algebraicClosure_iff.mpr
    ((iy.map (IntermediateField.adjoin F (Set.range t)).val).isAlgebraic)⟩
  obtain ⟨p,q,e⟩ := (mem_adjoin_range_iff F t y.val).mp y.property
  by_cases hq : MvPolynomial.aeval t q = 0
  · rw [hq,div_zero] at e
    exact ⟨0,by rw [map_zero];exact Subtype.ext e.symm⟩
  let f := algebraMap F B
  have h : z • (MvPolynomial.map f q) = MvPolynomial.map f p := by
    apply (algebraicIndependent_iff_injective_aeval.mp ht.algebraicClosure)
    unfold f B
    rw [map_smul,MvPolynomial.aeval_map_algebraMap,MvPolynomial.aeval_map_algebraMap,
      Algebra.smul_def]
    exact (eq_div_iff hq).mp e
  obtain ⟨i,hi⟩ : ∃ i, q.coeff i ≠ 0 := by
    by_contra! all
    exact hq (by rw [show q = 0 from MvPolynomial.ext q 0 fun i => by simp [all],map_zero])
  have c := congrArg (fun a : MvPolynomial ι B => a.coeff i) h
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_map,MvPolynomial.coeff_map,smul_eq_mul] at c
  have v : algebraMap F B (p.coeff i / q.coeff i) = z := by
    rw [map_div₀]
    exact (div_eq_iff ((map_ne_zero_iff _ (algebraMap F B).injective).mpr hi)).mpr c.symm
  exact ⟨p.coeff i / q.coeff i,Subtype.ext (congrArg (fun b : B => (b : K)) v)⟩

def Kills (F : Type) [Field F] (D n : ℕ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra F E] (z : E), IsOfFinOrder z →
    (minpoly F z).natDegree ≤ D → z ^ n = 1

theorem finiteLift {F K : Type} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (D n : ℕ) (ok : Kills F (finrank F K * D) n) : Kills K D n := by
  intro E _ _ z hz deg
  have iz : IsIntegral K z := integralRoot z hz
  let L := K⟮z⟯
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional iz
  let _ := Algebra.compHom L (algebraMap F K)
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F L := Module.Finite.trans K L
  let x : L := ⟨z,mem_adjoin_simple_self K z⟩
  have fx : IsOfFinOrder x := by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf z,hz.orderOf_pos,Subtype.ext (by
      change z ^ orderOf z = 1
      exact pow_orderOf_eq_one z)⟩
  have l : (minpoly F x).natDegree ≤ Module.finrank F K * D := by
    apply le_trans (minpoly.natDegree_le x)
    rw [← Module.finrank_mul_finrank F K L]
    exact Nat.mul_le_mul_left _ ((IntermediateField.adjoin.finrank iz).le.trans deg)
  exact congrArg Subtype.val (ok L x fx l)

theorem relativeLift {F K : Type} [Field F] [Field K] [Algebra F K]
    (rel : ∀ x : K, IsIntegral F x → x ∈ Set.range (algebraMap F K))
    (D n : ℕ) (ok : Kills F D n) : Kills K D n := by
  intro E _ _ z hz deg
  let _ := Algebra.compHom E (algebraMap F K)
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have iz : IsIntegral F z := integralRoot z hz
  have jz : IsIntegral K z := integralRoot z hz
  have lift : minpoly K z ∈ Polynomial.lifts (algebraMap F K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact rel _ (isIntegral_coeff_of_dvd _ _ (minpoly.monic iz) (minpoly.monic jz)
      (minpoly.dvd_map_of_isScalarTower F K z) i)
  obtain ⟨p,he⟩ := (mem_lifts _).mp lift
  have ne : p ≠ 0 := by
    intro hp
    exact (minpoly.ne_zero jz) (he.symm.trans (by rw [hp,Polynomial.map_zero]))
  have ev : aeval z p = 0 := by
    rw [← aeval_map_algebraMap K,he,minpoly.aeval]
  apply ok E z hz
  have l := natDegree_le_of_dvd (minpoly.dvd F z ev) ne
  rw [← he,natDegree_map] at deg
  exact l.trans deg

def zeroM (d : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 * d)).filter
    (fun j => j.totient ≤ d)).lcm id

theorem zeroDvd {d j : ℕ} (pos : 0 < j) (ht : j.totient ≤ d) : j ∣ zeroM d := by
  induction j using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one => exact one_dvd _
  | prime_pow p n hp hn =>
    have upper : p^n ≤ 2 * d := by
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
    have sub : ∀ k, k ∣ a*b → k.totient ≤ d :=
      fun k hk => (Nat.le_of_dvd (Nat.totient_pos.mpr pos) (Nat.totient_dvd_of_dvd hk)).trans ht
    exact h.mul_dvd_of_dvd_of_dvd
      (ia (by omega) (sub a (dvd_mul_right _ _)))
      (ib (by omega) (sub b (dvd_mul_left _ _)))

theorem ratKill (D : ℕ) : Kills ℚ D (zeroM D) := by
  intro E _ a z hz deg
  have := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let std : Algebra ℚ E := by clear deg a; infer_instance
  have eq : (minpoly ℚ z).natDegree = (orderOf z).totient := by
    rw [← cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf z) hz.orderOf_pos,natDegree_cyclotomic]
  rw [Subsingleton.elim a std] at deg
  exact orderOf_dvd_iff_pow_eq_one.mp (zeroDvd hz.orderOf_pos (eq ▸ deg))

def residueM (p D : ℕ) := (Finset.Icc 1 D).lcm (fun j => p^j-1)

theorem finiteKill (p D : ℕ) [Fact p.Prime] : Kills (ZMod p) D (residueM p D) := by
  classical
  intro E _ _ z hz deg
  have iz : IsIntegral (ZMod p) z := integralRoot z hz
  let L := (ZMod p)⟮z⟯
  have : FiniteDimensional (ZMod p) L := IntermediateField.adjoin.finiteDimensional iz
  have : Finite L := Module.finite_of_finite (ZMod p)
  let _ := Fintype.ofFinite L
  let x : L := ⟨z,mem_adjoin_simple_self (ZMod p) z⟩
  have nx : x ≠ 0 := fun h => hz.isUnit.ne_zero (congrArg Subtype.val h)
  have dvd : Fintype.card L - 1 ∣ residueM p D := by
    rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card]
    exact Finset.dvd_lcm (f := fun j => p^j-1) (b := finrank (ZMod p) L)
      (Finset.mem_Icc.mpr ⟨finrank_pos, (IntermediateField.adjoin.finrank iz).le.trans deg⟩)
  obtain ⟨k,ek⟩ := dvd
  have ex : x ^ residueM p D = 1 := by
    rw [ek,pow_mul,FiniteField.pow_card_sub_one_eq_one x nx,one_pow]
  exact congrArg Subtype.val ex

theorem transfer {ι F K : Type} [Field F] [Field K] [Algebra F K] (fg : WG.Passage.GeneratedField K)
    {t : ι → K} (ht : IsTranscendenceBasis F t) (d n : ℕ)
    (ok : Kills F (finrank (IntermediateField.adjoin F (Set.range t)) K * d.factorial) n) :
    Kills K d.factorial n := by
  let L := IntermediateField.adjoin F (Set.range t)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp (fg L)
  have : Algebra.IsAlgebraic L K := ht.isAlgebraic_field
  have : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact finiteLift (F := L) d.factorial n
    (relativeLift (constants ht.1) _ n ok)

theorem generated {K : Type} [Field K] (fg : Field.FG K) : WG.Passage.GeneratedField K := by
  intro F _ _
  obtain ⟨s,e⟩ := Field.fg_iff_fg_top_bot.mp fg
  refine ⟨s,top_unique ?_⟩
  intro x _
  have inc : (IntermediateField.adjoin (⊥ : Subfield K) (s : Set K)).toSubfield ≤
      (IntermediateField.adjoin F (s : Set K)).toSubfield := by
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨y,rfl⟩
      exact (bot_le : (⊥ : Subfield K) ≤ _) y.property
    · exact IntermediateField.subset_adjoin _ _
  exact inc (show x ∈ IntermediateField.adjoin (⊥ : Subfield K) (s : Set K) by rw [e]; trivial)

theorem residuePos {p D : ℕ} (hp : p.Prime) : 0 < residueM p D := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  have one := Nat.one_lt_pow (show j ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hj).1) hp.one_lt
  exact Nat.ne_of_gt (Nat.sub_pos_of_lt one)

theorem zeroPos (D : ℕ) : 0 < zeroM D := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro j hj
  exact Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1

end WG.FGWord

namespace WG.FGWord
open Module Polynomial WG.Power WG.Spectrum WG.Law WG.Step WG.Hull

variable {K E G : Type} [Field K] [Field E] [Group G] {d n m : ℕ}

/-- In positive characteristic, interpolation followed by Frobenius
covers every multiplicity at once. -/
theorem frobeniusSpan {p : ℕ} [Fact p.Prime] [CharP E p] [IsAlgClosed E]
    (T : Module.End E (Fin d → E))
    (sep : ∀ x y : E, T.HasEigenvalue x → T.HasEigenvalue y → x^m=y^m → x^n=y^n) :
    T^(p^(Nat.clog p d)*n) ∈ Submodule.span E (Set.range (fun j : ℕ => (T^m)^j)) := by
  have ev : ∀ x ∈ T.charpoly.roots, T.HasEigenvalue x := fun x hx =>
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp hx)
  obtain ⟨Y,hy,roots⟩ := interpolate T.charpoly.roots (m := m) (n := n)
    (fun x y hx hy => sep x y (ev x hx) (ev y hy))
  have card : T.charpoly.roots.card ≤ p^(Nat.clog p d) := by
    refine le_trans (Polynomial.card_roots' _) ?_
    rw [LinearMap.charpoly_natDegree,Module.finrank_pi,Fintype.card_fin]
    exact Nat.le_pow_clog (Fact.out : p.Prime).one_lt d
  have dv : T.charpoly ∣ (X^n - Y)^(p^(Nat.clog p d)) := by
    apply dvd_trans _ (pow_dvd_pow _ card)
    have u := splitPower _ _ roots
    rw [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (LinearMap.charpoly_monic T)] at u
    exact u
  rw [sub_pow_char_pow,← pow_mul,Nat.mul_comm n] at dv
  have eq := _root_.map_dvd (aeval T) dv
  rw [LinearMap.aeval_self_charpoly,zero_dvd_iff,map_sub,aeval_X_pow,sub_eq_zero] at eq
  rw [← Submonoid.coe_powers,Submonoid.powers_eq_closure,← Algebra.adjoin_eq_span,eq]
  exact subRange T m ((aeval (R := E) (X^m : E[X])).range.pow_mem hy _)

def Shape (K : Type) [Field K] (d n M : ℕ) : Prop :=
  (CharZero K ∧ M = n) ∨ ∃ p : ℕ, p.Prime ∧ CharP K p ∧ M = p^(Nat.clog p d)*n

variable {M : ℕ}

theorem exponentPos (shape : Shape K d n M) (hn : 0 < n) : 0 < M := by
  rcases shape with ⟨_,rfl⟩|⟨p,hp,_,rfl⟩
  · exact hn
  · exact Nat.mul_pos (pow_pos hp.pos _) hn

theorem separate [Algebra K E] (kill : Kills K d.factorial n)
    (A : Matrix (Fin d) (Fin d) K) {x y : E}
    (hx : Polynomial.aeval x A.charpoly = 0) (hy : Polynomial.aeval y A.charpoly = 0)
    (hm : 0 < m) (eq : x^m = y^m) : x^n = y^n := by
  by_cases h : x = y
  · rw [h]
  have ny : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at eq
    exact h (eq_zero_of_pow_eq_zero eq)
  have hz : IsOfFinOrder (x/y) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    rw [div_pow,eq, div_self (pow_ne_zero _ ny)]
  have deg := twoRoots A.charpoly_monic hx hy h
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at deg
  have small : d*(d-1) ≤ d.factorial := by
    cases d with
    | zero => simp
    | succ d =>
      rw [Nat.factorial_succ,Nat.add_sub_cancel]
      exact Nat.mul_le_mul_left _ (Nat.self_le_factorial d)
  have power := kill E (x/y) hz (deg.trans small)
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ ny)] at power
  exact power

theorem fromMatrix [Algebra K E] (A : Square K d) (T : Module.End E (Fin d → E))
    (entries : ∀ x i, T x i = ∑ j, algebraMap K E (A i j) * x j)
    {a : E} (ev : T.HasEigenvalue a) : Polynomial.aeval a A.charpoly = 0 := by
  have h : LinearMap.toMatrix' T = A.map (algebraMap K E) := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_toMatrix']
    exact LinearMap.ext (fun x => funext (entries x))
  rw [Polynomial.aeval_def,← Polynomial.eval_map,← Matrix.charpoly_map,← h,
    ← LinearMap.toMatrix_eq_toMatrix',LinearMap.charpoly_toMatrix]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp ev

theorem groupSwaps (kill : Kills K d.factorial n) (shape : Shape K d n M) (hn : 0 < n)
    (ρ : G →* Square K d) (inj : Function.Injective ρ)
    {D : Subgroup G} (vg : Group.IsVirtuallyNilpotent D)
    {x y : G} (hx : x ∈ D) (hy : y ∈ D) :
    (swaps (· * ·) d (x^M) (y^M)).1 = (swaps (· * ·) d (x^M) (y^M)).2 := by
  let L := AlgebraicClosure K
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
  have sep : ∀ a b : L, (T z).HasEigenvalue a → (T z).HasEigenvalue b →
      a^m = b^m → a^n = b^n := by
    intro a b ha hb eq
    exact separate kill (ρ z) (fromMatrix _ (T z) (entries z) ha)
      (fromMatrix _ (T z) (entries z) hb) hm eq
  rcases shape with ⟨h,rfl⟩ | ⟨p,hp,h,rfl⟩
  · have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    exact inSpan (T z) inv hm hn sep
  · have : Fact p.Prime := ⟨hp⟩
    have : CharP L p := (Algebra.charP_iff K L p).mp h
    exact frobeniusSpan (p := p) (T z) sep

end WG.FGWord

namespace WG.FGWord
open WG.Power
open WG.Statement WG.Rail WG.MathBridge WG.Linear WG.Law WG.MatrixRank

variable {s d n M : ℕ} {K : Type} [Field K]

theorem localSwaps (fg : WG.Passage.GeneratedField K) (kill : Kills K d.factorial n)
    (shape : Shape K d n M) (hn : 0 < n)
    (A : Fin s → Mat K d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField K)) A)
    (p : Mat K d) (hp : mm (mathField K) p p = p)
    {x y : Mat K d} (hx : member (mm (mathField K)) A x)
    (hy : member (mm (mathField K)) A y)
    (ux : UnitAt (mm (mathField K)) p x) (uy : UnitAt (mm (mathField K)) p y) :
    let op := mm (mathField K) (d := d)
    let k := M - 1
    (swaps op d (WG.Law.pow op x k) (WG.Law.pow op y k)).1 =
    (swaps op d (WG.Law.pow op x k) (WG.Law.pow op y k)).2 := by
  intro op k
  let F := mathField K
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
  let ρ : U →* Matrix (Fin d) (Fin d) K := {
    toFun := f
    map_one' := one.trans (unitMat_eq_one K d)
    map_mul' := fun i j => (hom i j).trans (mm_eq_mul _ _) }
  have faith : Function.Injective ρ := fun _ _ h => inj _ _ h
  have vn := WG.Forward.finiteCase K fg d hd U ρ faith 2 c no2
  have ha : a ∈ Subgroup.closure (Set.range c) :=
    Subgroup.subset_closure ⟨0,by simp [c]⟩
  have hb : b ∈ Subgroup.closure (Set.range c) :=
    Subgroup.subset_closure ⟨1,by simp [c]⟩
  have eq := WG.FGWord.groupSwaps kill shape hn ρ faith vn ha hb
  let j : U → Mat K d := Subtype.val
  have mul : ∀ u v : U, j (u*v) = op (j u) (j v) := fun _ _ => rfl
  have he := swapMap (a := (· * ·)) (b := op) j mul d
    (WG.Law.pow (· * ·) a k) (WG.Law.pow (· * ·) b k)
  rw [powMap (a := (· * ·)) (b := op) j mul,powMap (a := (· * ·)) (b := op) j mul,
    powNat,powNat,show k+1 = M from Nat.sub_add_cancel (exponentPos shape hn)] at he
  exact (congrArg Prod.fst he).symm.trans ((congrArg j eq).trans (congrArg Prod.snd he))

theorem listLaw (fg : WG.Passage.GeneratedField K) (kill : Kills K d.factorial n)
    (shape : Shape K d n M) (hn : 0 < n)
    (A : Fin s → Mat K d) (hd : 0 < d)
    (nf : NoFreePair (mm (mathField K)) A) :
    ∀ x y, member (mm (mathField K)) A x → member (mm (mathField K)) A y →
      (law (mm (mathField K)) d (M - 1) d x y).1 =
      (law (mm (mathField K)) d (M - 1) d x y).2 := by
  let F := mathField K
  apply fixedSteps (mm_assoc F) (data F d) hd
  intro x y hx hy _ cube sand
  obtain ⟨p,hp,_,_,first,second⟩ := sandwiches (matrixStable F d) cube sand
  exact WG.FGWord.localSwaps fg kill shape hn A hd nf p hp
    (member_mul (mm_assoc F) (member_mul (mm_assoc F) hx hx) hx)
    (member_mul (mm_assoc F) (member_mul (mm_assoc F) hx hy) hx) first second

end WG.FGWord

namespace WG.FGWord
open WG.Law WG.Statement WG.Public Module

variable {K : Type} [Field K] {d n M : ℕ}

def words (d M : ℕ) : List Bool × List Bool :=
  law (· ++ ·) d (M - 1) d [false] [true]

abbrev Sq (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K

def HasFree (S : Subsemigroup (Sq K d)) : Prop :=
  ∃ p : Bool → Sq K d, (∀ i, p i ∈ S) ∧
    ∀ u v : List Bool, u ≠ [] → v ≠ [] → (u.map p).prod = (v.map p).prod → u = v

def Satisfies (S : Subsemigroup (Sq K d)) (u v : List Bool) : Prop :=
  ∀ p : Bool → Sq K d, (∀ i, p i ∈ S) → (u.map p).prod = (v.map p).prod

def Conclusion (K : Type) [Field K] (d M : ℕ) : Prop :=
  0 < M ∧ (words d M).1 ≠ [] ∧ (words d M).2 ≠ [] ∧ (words d M).1 ≠ (words d M).2 ∧
  (words d M).1.length = (3*M*2^d)^d ∧ (words d M).2.length = (3*M*2^d)^d ∧
  ∀ S : Subsemigroup (Sq K d),
    (¬ HasFree S ↔ Satisfies S (words d M).1 (words d M).2)

theorem result (fg : Field.FG K) (hd : 0 < d)
    (kill : Kills K d.factorial n) (shape : Shape K d n M) (hn : 0 < n) :
    Conclusion K d M := by
  have pos := exponentPos shape hn
  have dis := syntaxDistinct d (M - 1)
  have len := WG.Uniform.lawLength d d (M - 1) [false] [true] rfl
  rw [Nat.sub_add_cancel pos,show [false].length = 1 from rfl,mul_one] at len
  refine ⟨pos,dis.2.2.1,dis.2.2.2,dis.2.1,len.1,len.2,?_⟩
  intro S
  constructor
  · intro no p hp
    let A : Fin 2 → Sq K d := fun i => if i = 0 then p false else p true
    have sub : Subsemigroup.closure (Set.range A) ≤ S := by
      apply Subsemigroup.closure_le.mpr
      rintro _ ⟨i,rfl⟩
      unfold A
      split <;> apply hp
    have nf : ¬ WG.Public.Free A :=
      fun ⟨q,hq,b⟩ => no ⟨q,fun i => sub (hq i),b⟩
    have x := (WG.Public.generated A (p false)).mpr (Subsemigroup.subset_closure ⟨0,rfl⟩)
    have y := (WG.Public.generated A (p true)).mpr (Subsemigroup.subset_closure ⟨1,rfl⟩)
    have r := listLaw (generated fg) kill shape hn A hd
    rw [WG.RealTwo.ordinaryMul] at r
    have h := r ((WG.Public.free_iff A).mpr nf) _ _ x y
    let ev := fun w : List Bool => (w.map p).prod
    have hom : ∀ u v, ev (u++v) = ev u * ev v := by simp [ev]
    have e := evalLaw (m := (· * ·)) ev hom d (M - 1) d [false] [true]
    rw [show ev [false] = p false by simp [ev],show ev [true] = p true by simp [ev]] at e
    exact (congrArg Prod.fst e).trans (h.trans (congrArg Prod.snd e).symm)
  · rintro h ⟨p,hp,free⟩
    exact dis.2.1 (free _ _ dis.2.2.1 dis.2.2.2 (h p hp))

/-- The degree parameter of (4.1), with the chosen transcendence basis. -/
noncomputable def degree {ι F : Type} [Field F] [Algebra F K] (t : ι → K) (d : ℕ) :=
  finrank (IntermediateField.adjoin F (Set.range t)) K * d.factorial

/-- Proposition 6.1, characteristic zero, with no restriction on
the generation of the subsemigroup. -/
theorem zeroCase [CharZero K] (fg : Field.FG K) (hd : 0 < d)
    {ι : Type} {t : ι → K} (ht : IsTranscendenceBasis ℚ t) :
    Conclusion K d (zeroM (degree (F := ℚ) t d)) := by
  exact result fg hd (transfer (generated fg) ht d _ (ratKill _))
    (Or.inl ⟨inferInstance,rfl⟩) (zeroPos _)

attribute [local instance] ZMod.algebra

/-- Proposition 6.1, positive characteristic. The exponent includes
the least power of the characteristic at least d. -/
theorem primeCase {p : ℕ} [Fact p.Prime] [CharP K p]
    (fg : Field.FG K) (hd : 0 < d) {ι : Type} {t : ι → K}
    (ht : IsTranscendenceBasis (ZMod p) t) :
    Conclusion K d (p ^ Nat.clog p d * residueM p (degree (F := ZMod p) t d)) := by
  exact result fg hd (transfer (generated fg) ht d _ (finiteKill p _))
    (Or.inr ⟨p,Fact.out,inferInstance,rfl⟩) (residuePos Fact.out)

/-- A single word pair for all subsemigroups of the matrix monoid. -/
theorem proposition61 (fg : Field.FG K) (hd : 0 < d) : ∃ M, Conclusion K d M := by
  obtain ⟨p,hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with prime | rfl
  · have : Fact p.Prime := ⟨prime⟩
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis (ZMod p) K
    exact ⟨_, primeCase fg hd hs⟩
  · have := CharP.charP_to_charZero K
    obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ K
    exact ⟨_, zeroCase fg hd hs⟩

end WG.FGWord
#print axioms WG.FGWord.constants
#print axioms WG.FGWord.transfer
#print axioms WG.FGWord.frobeniusSpan
#print axioms WG.FGWord.groupSwaps
#print axioms WG.FGWord.result
#print axioms WG.FGWord.zeroCase
#print axioms WG.FGWord.primeCase
#print axioms WG.FGWord.proposition61
#check WG.FGWord.zeroCase
#check WG.FGWord.primeCase
#print WG.FGWord.Conclusion
#print WG.FGWord.HasFree
#print WG.FGWord.Satisfies
#print WG.FGWord.words
#print WG.FGWord.zeroM
#print WG.FGWord.residueM
#print WG.FGWord.degree

namespace WG.Many

open WG.Fixed
universe u
variable {K : Type} [Field K] {d s m : ℕ} {ι : Type u} [DecidableEq ι]

/-- With all the other variables fixed, a matrix entry has degree at most
the number of occurrences of the variable being varied. -/
theorem coordinate (p : ι → Mat K d) (a : ι) (w : List ι) (i j : Fin d) :
    (fun X => (w.map (Function.update p a X)).prod i j) ∈ space K d (w.count a) := by
  induction w generalizing i j with
  | nil => exact constant _ _
  | cons b w ih =>
    by_cases h : b = a
    · subst b
      rw [List.count_cons_self,Nat.add_comm]
      simpa only [List.map_cons,List.prod_cons,Function.update_self] using
        matrixMul (f := fun X => X) (g := fun X => (w.map (Function.update p a X)).prod)
          entry ih i j
    · rw [List.count_cons_of_ne h]
      simpa only [List.map_cons,List.prod_cons,Function.update_of_ne h,zero_add] using
        matrixMul (f := fun _ => p b) (g := fun X => (w.map (Function.update p a X)).prod)
          (fun i j => constant 0 (p b i j)) ih i j

theorem vary {A : Fin s → Mat K d} {B : Set (Mat K d)} (cover : Covers A m B)
    {x y : List ι} (p : ι → Mat K d) (a : ι)
    (hx : x.count a ≤ m) (hy : y.count a ≤ m)
    (tested : ∀ X ∈ B,
      (x.map (Function.update p a X)).prod = (y.map (Function.update p a X)).prod)
    (X : Mat K d) (hX : X ∈ Subsemigroup.closure (Set.range A)) :
    (x.map (Function.update p a X)).prod = (y.map (Function.update p a X)).prod := by
  ext i j
  let f : space K d m := ⟨fun Y => (x.map (Function.update p a Y)).prod i j,
    increase (coordinate p a x i j) hx⟩
  let g : space K d m := ⟨fun Y => (y.map (Function.update p a Y)).prod i j,
    increase (coordinate p a y i j) hy⟩
  have eq : ∀ F ∈ Submodule.span K (sample m '' B), F f = F g := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨Y,hy,rfl⟩ := h
      exact congrArg (fun M : Mat K d => M i j) (tested Y hy)
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply,LinearMap.add_apply,a,b]
    | smul c _ _ a => rw [LinearMap.smul_apply,LinearMap.smul_apply,a]
  exact eq _ (cover X hX)

/-- Change the allowed values of a single variable at each induction step. -/
theorem familyTest [Fintype ι] {A : Fin s → Mat K d} {B : Set (Mat K d)}
    (cover : Covers A m B) (sub : B ⊆ Subsemigroup.closure (Set.range A))
    {x y : List ι} (hx : ∀ i, x.count i ≤ m) (hy : ∀ i, y.count i ≤ m) :
    (∀ p : ι → Mat K d, (∀ i, p i ∈ Subsemigroup.closure (Set.range A)) →
        (x.map p).prod = (y.map p).prod) ↔
      ∀ p : ι → Mat K d, (∀ i, p i ∈ B) → (x.map p).prod = (y.map p).prod := by
  constructor
  · exact fun h p hp => h p (fun i => sub (hp i))
  intro test
  have step : ∀ T : Finset ι, ∀ p : ι → Mat K d,
      (∀ i ∈ T, p i ∈ Subsemigroup.closure (Set.range A)) →
      (∀ i ∉ T, p i ∈ B) → (x.map p).prod = (y.map p).prod := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro p _ h
      exact test _ (fun i => h i (Finset.notMem_empty _))
    | @insert a T ha ih =>
      intro p hp hB
      have ok : ∀ X ∈ B, (x.map (Function.update p a X)).prod =
          (y.map (Function.update p a X)).prod := by
        intro X hX
        apply ih
        · intro i hi
          have ne : i ≠ a := by rintro rfl; exact ha hi
          rw [Function.update_of_ne ne]
          exact hp _ (Finset.mem_insert_of_mem hi)
        · intro i hi
          by_cases eq : i = a
          · subst i
            rwa [Function.update_self]
          rw [Function.update_of_ne eq]
          exact hB _ (by simp [eq,hi])
      have e := vary cover p a (hx a) (hy a) ok _ (hp a (Finset.mem_insert_self _ _))
      simpa only [Function.update_eq_self] using e
  intro p hp
  exact step Finset.univ p (fun i _ => hp i) (by simp)

/-- A common set of short positive representatives works simultaneously for
all finite alphabets and all pairs of words of bounded separate multiplicity. -/
theorem representatives (A : Fin s → Mat K d) (m : ℕ) :
    ∃ b ≤ bound d m, ∃ w : Fin b → List (Fin s),
      (∀ j, w j ≠ [] ∧ (w j).length ≤ bound d m) ∧
      ∀ (ι : Type u) [Fintype ι] [DecidableEq ι] (x y : List ι),
        (∀ i, x.count i ≤ m) → (∀ i, y.count i ≤ m) →
        ((∀ p : ι → Mat K d, (∀ i, p i ∈ Subsemigroup.closure (Set.range A)) →
             (x.map p).prod = (y.map p).prod) ↔
          ∀ q : ι → Fin b,
            (x.map (fun i => ((w (q i)).map A).prod)).prod =
            (y.map (fun i => ((w (q i)).map A).prod)).prod) := by
  obtain ⟨b,hb,B,rep,cover⟩ := smallFamily A m
  have each : ∀ j, ∃ w : List (Fin s),
      w ≠ [] ∧ w.length ≤ bound d m ∧ (w.map A).prod = B j := rep
  choose w nw len eq using each
  refine ⟨b,hb,w,fun j => ⟨nw j,len j⟩,?_⟩
  intro ι fi de x y hx hy
  have sub : Set.range B ⊆ Subsemigroup.closure (Set.range A) := by
    rintro _ ⟨j,rfl⟩
    exact shortMem A _ (rep j)
  apply (familyTest cover sub hx hy).trans
  simp_rw [eq]
  constructor
  · exact fun h q => h _ (fun i => Set.mem_range_self (q i))
  intro h p hp
  have all : ∀ i, ∃ j, B j = p i := hp
  choose q hq using all
  have e := h q
  rwa [show (fun i => B (q i)) = p from funext hq] at e

end WG.Many

#check WG.Many.representatives
#print axioms WG.Many.coordinate
#print axioms WG.Many.vary
#print axioms WG.Many.familyTest
#print axioms WG.Many.representatives

namespace WG.RankDeletion

open Matrix

universe u
variable {K : Type u} [Field K] {d s t : ℕ}

abbrev Sq (K : Type u) (d : ℕ) := Matrix (Fin d) (Fin d) K

/-- This includes the zero matrix, even when the index type is empty. -/
theorem factor {X : Sq K d} (h : X.rank ≤ 1) :
    ∃ a b : Fin d → K, X = vecMulVec a b := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  let c : Fin d → Submodule.span K (Set.range X.col) :=
    fun j => ⟨X.col j,Submodule.subset_span (Set.mem_range_self j)⟩
  choose b hb using fun j => hv (c j)
  refine ⟨v.val,b,?_⟩
  ext i j
  have e : b j * v.val i = X i j := congrArg (fun w => w.val i) (hb j)
  exact e.symm.trans (mul_comm _ _)

/-- Sandwiching by X of rank at most one takes values in the span of X. -/
theorem corner {X : Sq K d} (h : X.rank ≤ 1) (Y : Sq K d) :
    ∃ a : K, X * Y * X = a • X := by
  obtain ⟨u,v,rfl⟩ := factor h
  rw [vecMulVec_mul,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  exact ⟨_,rfl⟩

theorem collision {X : Sq K d} (h : X.rank ≤ 1) (Y : Sq K d) :
    X * (Y * (X * X)) = X * (X * (Y * X)) := by
  obtain ⟨a,e⟩ := corner h Y
  calc
    _ = (X * Y * X) * X := by simp only [mul_assoc]
    _ = X * (X * Y * X) := by rw [e,Matrix.smul_mul,Matrix.mul_smul]
    _ = _ := by simp only [mul_assoc]

/-- All high-rank positive products survive, even for infinite generating sets. -/
theorem survives {A B : Set (Sq K d)} (keep : ∀ X ∈ A, 1 < X.rank → X ∈ B)
    {X : Sq K d} (hx : X ∈ Subsemigroup.closure A) (high : 1 < X.rank) :
    X ∈ Subsemigroup.closure B := by
  induction hx using Subsemigroup.closure_induction with
  | mem x h => exact Subsemigroup.subset_closure (keep x h high)
  | mul x y _ _ ix iy =>
    exact (Subsemigroup.closure B).mul_mem
      (ix (high.trans_le (rank_mul_le_left x y)))
      (iy (high.trans_le (rank_mul_le_right x y)))

/-- Free pairs survive arbitrary deletions of letters of rank at most one. -/
theorem sets {A B : Set (Sq K d)} (sub : B ⊆ A)
    (keep : ∀ X ∈ A, 1 < X.rank → X ∈ B) :
    WG.Journal.FreeInside (Subsemigroup.closure A) ↔
      WG.Journal.FreeInside (Subsemigroup.closure B) := by
  constructor
  · rintro ⟨p,m,f⟩
    refine ⟨p,?_,f⟩
    intro i
    apply survives keep (m i)
    by_contra! low
    have bad := f [i,!i,i,i] [i,i,!i,i] (by simp) (by simp)
      (by simpa using collision low (p (!i)))
    cases i <;> simp at bad
  · rintro ⟨p,m,f⟩
    exact ⟨p,fun i => Subsemigroup.closure_mono sub (m i),f⟩

theorem erase_free {A : Fin s → Sq K d} {B : Fin t → Sq K d}
    (sub : Set.range B ⊆ Set.range A)
    (keep : ∀ i, 1 < (A i).rank → A i ∈ Set.range B) :
    WG.Public.Free A ↔ WG.Public.Free B := by
  apply sets sub
  rintro _ ⟨i,rfl⟩
  exact keep i

theorem empty (B : Fin 0 → Sq K d) : ¬ WG.Public.Free B := by
  rintro ⟨p,m,_⟩
  have h := m false
  rw [Set.range_eq_empty, Subsemigroup.closure_empty] at h
  exact h

theorem none_left (A : Fin s → Sq K d) (low : ∀ i, (A i).rank ≤ 1) :
    ¬ WG.Public.Free A := by
  let B : Fin 0 → Sq K d := Fin.elim0
  have sub : Set.range B ⊆ Set.range A := by rw [Set.range_eq_empty]; exact Set.empty_subset _
  exact fun h => empty B ((erase_free sub fun i hi => False.elim (not_lt_of_ge (low i) hi)).mp h)

/-- The actual finite list obtained by retaining exactly the high-rank indices. -/
noncomputable def retained (A : Fin s → Sq K d) : List (Sq K d) :=
  (List.ofFn A).filter (fun X => decide (1 < X.rank))

theorem retained_mem (A : Fin s → Sq K d) (X : Sq K d) :
    X ∈ Set.range (retained A).get ↔ X ∈ Set.range A ∧ 1 < X.rank := by
  rw [Set.range_list_get]
  simp [retained,List.mem_ofFn]

/-- Lemma 7.1, including the case that no generators survive. -/
theorem deleteLow (A : Fin s → Sq K d) :
    (WG.Public.Free A ↔ WG.Public.Free (retained A).get) ∧
    (retained A = [] → ¬ WG.Public.Free A) := by
  have eq : WG.Public.Free A ↔ WG.Public.Free (retained A).get := by
    apply erase_free
    · exact fun X h => ((retained_mem A X).mp h).1
    · exact fun i h => (retained_mem A _).mpr ⟨Set.mem_range_self i,h⟩
  refine ⟨eq,fun e => none_left A ?_⟩
  intro i
  by_contra! h
  have m := (retained_mem A _).mpr ⟨Set.mem_range_self i,h⟩
  rw [Set.range_list_get,e] at m
  exact List.not_mem_nil m

/-- The empty positive alphabet has empty balls in every degree. -/
theorem no_letters (A : Fin 0 → Sq K d) : WG.Journal.Subexp A := by
  have emp (n : ℕ) : WG.Public.ball A n = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨w,ne,_,_⟩
    cases w with
    | nil => exact ne rfl
    | cons i _ => exact Fin.elim0 i
  rintro ⟨c,hc,he⟩
  obtain ⟨n,hn⟩ := he.exists
  simp only [emp,Set.ncard_empty,Nat.cast_zero] at hn
  exact (not_lt_of_ge hn) (pow_pos (lt_trans zero_lt_one hc) n)

theorem alternative (hd : 0 < d) (A : Fin s → Sq K d) :
    WG.Journal.Subexp A ↔ ¬ WG.Public.Free A := by
  cases s with
  | zero => exact iff_of_true (no_letters A) (empty A)
  | succ n => exact (WG.Journal.real_ball_iff A).trans (WG.Public.matrix A hd (Nat.succ_pos n)).1

theorem erase_growth (hd : 0 < d) {A : Fin s → Sq K d} {B : Fin t → Sq K d}
    (sub : Set.range B ⊆ Set.range A)
    (keep : ∀ i, 1 < (A i).rank → A i ∈ Set.range B) :
    WG.Journal.Subexp A ↔ WG.Journal.Subexp B :=
  (alternative hd A).trans ((not_congr (erase_free sub keep)).trans (alternative hd B).symm)

theorem deleteGrowth (hd : 0 < d) (A : Fin s → Sq K d) :
    WG.Journal.Subexp A ↔ WG.Journal.Subexp (retained A).get :=
  (alternative hd A).trans ((not_congr (deleteLow A).1).trans (alternative hd _).symm)

end WG.RankDeletion

#check WG.RankDeletion.sets
#check WG.RankDeletion.erase_free
#check WG.RankDeletion.deleteLow
#check WG.RankDeletion.deleteGrowth
#print axioms WG.RankDeletion.factor
#print axioms WG.RankDeletion.corner
#print axioms WG.RankDeletion.sets
#print axioms WG.RankDeletion.erase_free
#print axioms WG.RankDeletion.none_left
#print axioms WG.RankDeletion.deleteLow
#print axioms WG.RankDeletion.no_letters
#print axioms WG.RankDeletion.alternative
#print axioms WG.RankDeletion.erase_growth
#print axioms WG.RankDeletion.deleteGrowth

namespace WG.Scan

open WG.TwoStep

universe u
variable {K : Type u} [Field K] {s : ℕ}

/-- Two searches in one traversal. The counter records one visit per list cell. -/
def pass {α : Type u} (p q : α → Bool) : List α → (Option α × Option α) × ℕ
  | [] => ((none,none),0)
  | X :: l =>
    let r := pass p q l
    ((if p X then some X else r.1.1, if q X then some X else r.1.2),r.2+1)

theorem pass_spec {α : Type u} (p q : α → Bool) (l : List α) :
    pass p q l = ((l.find? p,l.find? q),l.length) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    simp only [pass,ih,List.find?_cons,List.length_cons]
    cases p X <;> cases q X <;> rfl

def Good (A : Fin s → Mat K) (W : Mat K) :=
  ¬ Scalar W ∧ ∀ X, active A X → Signed X W

def fallback : Mat K := fun _ _ => 1

theorem scalar_iff (X : Mat K) : Scalar X ↔ X = X 0 0 • (1 : Mat K) := by
  constructor
  · rintro ⟨a,rfl⟩
    simp
  · exact fun h => ⟨_,h⟩

variable [DecidableEq K]

def ordinary (X : Mat K) : Bool := decide (X.det ≠ 0 ∧ X ≠ X 0 0 • (1 : Mat K))
def priority (X : Mat K) : Bool := ordinary X && decide (tr X ≠ 0)
def fails (W X : Mat K) : Bool :=
  decide (X.det ≠ 0 ∧ ¬ (X*W = W*X ∨ X*W = -(W*X)))

theorem ordinary_ok (X : Mat K) : ordinary X = true ↔ X.det ≠ 0 ∧ ¬ Scalar X := by
  simp [ordinary,scalar_iff]
theorem priority_ok (X : Mat K) : priority X = true ↔ (X.det ≠ 0 ∧ ¬ Scalar X) ∧ tr X ≠ 0 := by
  simp [priority,ordinary_ok]
theorem fails_ok (W X : Mat K) : fails W X = true ↔ X.det ≠ 0 ∧ ¬ Signed X W := by
  simp [fails,Signed]

def propose (l : List (Mat K)) : Mat K × ℕ :=
  let r := pass priority ordinary l
  match r.1.1 with
  | some X => (center X,r.2)
  | none =>
    match r.1.2 with
    | none => (fallback,r.2)
    | some U =>
      let a := pass (fails U) (fun _ => false) l
      (match a.1.1 with
       | none => U
       | some V => center (U*V), r.2 + a.2)

/-- The last pass checks the proposed witness. -/
def run (l : List (Mat K)) : Option (Mat K) × ℕ :=
  let r := propose l
  let a := pass (fails r.1) (fun _ => false) l
  (if r.1 = r.1 0 0 • (1 : Mat K) ∨ a.1.1 ≠ none then none else some r.1,r.2 + a.2)

theorem cost (l : List (Mat K)) : (run l).2 ≤ 3*l.length := by
  have bound : (propose l).2 ≤ 2*l.length := by
    simp only [propose,pass_spec]
    split
    · simp; omega
    split <;> simp <;> omega
  simp only [run,pass_spec]
  omega

theorem completeCheck (A : Fin s → Mat K) (W : Mat K) :
    (List.ofFn A).find? (fails W) = none ↔ ∀ X, active A X → Signed X W := by
  rw [List.find?_eq_none]
  constructor
  · intro h X x
    by_contra bad
    exact h X (List.mem_ofFn.mpr x.1) ((fails_ok _ _).mpr ⟨x.2,bad⟩)
  · intro h X m e
    obtain ⟨dx,bad⟩ := (fails_ok _ _).mp e
    exact bad (h X ⟨List.mem_ofFn.mp m,dx⟩)

theorem gives (A : Fin s → Mat K) (W : Mat K) :
    (run (List.ofFn A)).1 = some W ↔
      (propose (List.ofFn A)).1 = W ∧ Good A W := by
  simp only [run]
  split
  · rename_i h
    constructor
    · simp
    · rintro ⟨rfl,ns,all⟩
      rw [pass_spec] at h
      exact False.elim (h.elim (fun e => ns ((scalar_iff _).mpr e))
        fun bad => bad ((completeCheck _ _).mpr all))
  · rename_i h
    rw [Option.some.injEq]
    rw [pass_spec] at h
    refine ⟨?_,fun g => g.1⟩
    intro e
    subst W
    exact ⟨rfl,fun a => (not_or.mp h).1 ((scalar_iff _).mp a),
      (completeCheck _ _).mp (not_not.mp (not_or.mp h).2)⟩

omit [DecidableEq K] in
theorem firstGood [CharZero K] {A : Fin s → Mat K} {X : Mat K}
    (t : Test A) (x : active A X) (ns : ¬ Scalar X) (tx : tr X ≠ 0) : Good A (center X) := by
  refine ⟨nonscalar ns,?_⟩
  intro G g
  by_cases tg : tr G = 0
  · by_cases h : tr (X*G) = 0
    · exact .inr (trless_anti (tr_center X) tg (trace_mul_center tg h))
    have c := commute t (.inr ⟨X,G,x,g,rfl⟩) (.inl x) h tx
    rw [mul_assoc] at c
    exact .inl (centered_comm (cancel x.2 c))
  exact .inl (centered_comm (commute t (.inl g) (.inl x) tg tx))

omit [DecidableEq K] in
theorem secondGood [CharZero K] {A : Fin s → Mat K} {U V : Mat K}
    (t : Test A) (z : ∀ X, active A X → ¬ Scalar X → tr X = 0)
    (u : active A U) (v : active A V) (hu : tr U = 0) (hv : tr V = 0)
    (bad : ¬ Signed V U) : Good A (center (U*V)) := by
  have nz : tr (U*V) ≠ 0 := fun h => bad (.inr (trless_anti hu hv h))
  have ns : ¬ Scalar (U*V) := by
    intro h
    have hc := scalar_comm h U
    rw [mul_assoc] at hc
    exact bad (.inl (cancel u.2 hc))
  have au : U * center (U*V) = -(center (U*V)*U) := by
    rw [bracket_eq hu hv]
    exact anti_bracket hu V
  have av : V * center (U*V) = -(center (U*V)*V) := by
    rw [bracket_eq hu hv,← neg_sub (V*U),mul_neg,neg_mul,anti_bracket hv]
  refine ⟨nonscalar ns,?_⟩
  intro G g
  by_cases sG : Scalar G
  · exact .inl (scalar_comm sG _)
  have hg := z G g sG
  have sx : short A (U*V) := .inr ⟨U,V,u,v,rfl⟩
  by_cases a : tr (U*G) = 0
  · by_cases b : tr (V*G) = 0
    · exact .inl (centered_comm (anti_twice (trless_anti hu hg a) (trless_anti hv hg b)))
    exact .inr (anti_drop v.2 av
      (centered_comm (commute t (.inr ⟨V,G,v,g,rfl⟩) sx b nz)))
  exact .inr (anti_drop u.2 au
    (centered_comm (commute t (.inr ⟨U,G,u,g,rfl⟩) sx a nz)))

theorem propose_good [CharZero K] {A : Fin s → Mat K} (t : Test A) :
    Good A (propose (List.ofFn A)).1 := by
  simp only [propose,pass_spec]
  cases hp : (List.ofFn A).find? priority with
  | some X =>
    obtain ⟨⟨dx,ns⟩,tx⟩ := (priority_ok X).mp (List.find?_some hp)
    exact firstGood t ⟨List.mem_ofFn.mp (List.mem_of_find?_eq_some hp),dx⟩ ns tx
  | none =>
    have z : ∀ X, active A X → ¬ Scalar X → tr X = 0 := by
      intro X x ns
      by_contra h
      exact List.find?_eq_none.mp hp X (List.mem_ofFn.mpr x.1)
        ((priority_ok X).mpr ⟨⟨x.2,ns⟩,h⟩)
    cases ho : (List.ofFn A).find? ordinary with
    | none =>
      change Good A fallback
      constructor
      · rintro ⟨a,e⟩
        have e' := congrArg (fun U : Mat K => U 0 1) e
        simp [fallback] at e'
      intro G g
      have sg : Scalar G := by
        by_contra ns
        exact List.find?_eq_none.mp ho G (List.mem_ofFn.mpr g.1) ((ordinary_ok G).mpr ⟨g.2,ns⟩)
      exact .inl (scalar_comm sg _)
    | some U =>
      obtain ⟨du,su⟩ := (ordinary_ok U).mp (List.find?_some ho)
      have u : active A U := ⟨List.mem_ofFn.mp (List.mem_of_find?_eq_some ho),du⟩
      change Good A (match (List.ofFn A).find? (fails U) with
                    | none => U
                    | some V => center (U*V))
      cases hb : (List.ofFn A).find? (fails U) with
      | none => exact ⟨su,(completeCheck _ _).mp hb⟩
      | some V =>
        obtain ⟨dv,bad⟩ := (fails_ok U V).mp (List.find?_some hb)
        have v : active A V := ⟨List.mem_ofFn.mp (List.mem_of_find?_eq_some hb),dv⟩
        have sv : ¬ Scalar V := fun h => bad (.inl (scalar_comm h _))
        exact secondGood t z u v (z U u su) (z V v sv) bad

/-- The returned matrix is a nonscalar witness exactly on the slow instances.
The cost counts visits to the given list, with field arithmetic and equality exact. -/
theorem threeScans (f : K →+* ℝ) (A : Fin s → Mat K) (hs : 0 < s) :
    (run (List.ofFn A)).2 ≤ 3*s ∧
    (∀ W, (run (List.ofFn A)).1 = some W → Good A W) ∧
    (WG.Journal.Subexp A ↔ ∃ W, (run (List.ofFn A)).1 = some W) := by
  let _ : CharZero K := ⟨fun i j h => by
    have e := congrArg f h
    rw [map_natCast,map_natCast] at e
    exact Nat.cast_injective (R := ℝ) e⟩
  refine ⟨by simpa using cost (List.ofFn A), fun W e => ((gives A W).mp e).2,?_⟩
  constructor
  · intro slow
    exact ⟨_,(gives A _).mpr ⟨rfl,propose_good (slow_test f hs slow)⟩⟩
  · rintro ⟨W,e⟩
    exact sign_slow f hs ⟨W,((gives A W).mp e).2⟩

end WG.Scan
#check WG.Scan.threeScans
#print axioms WG.Scan.cost
#print axioms WG.Scan.gives
#print axioms WG.Scan.propose_good
#print axioms WG.Scan.threeScans

namespace WG.LocalTree
open scoped ENNReal
theorem rateWitness :
    WG.Rate.omegaRate (fun n => (WG.Rate.letters Nat.succ n).ncard) = 0 ∧
    ENNReal.ofReal (Real.log 2 / 4) ≤
      WG.Rate.omegaRate (fun n => (WG.Rate.products letter Nat.succ n).ncard) :=
  ⟨example24.2.2.2.1,log_rate⟩
end WG.LocalTree
#print axioms WG.LocalTree.rateWitness
#print axioms WG.LocalTree.cost_formula
#check WG.LocalTree.rateWitness
#check WG.FGWord.proposition61
#print WG.Scan.run
#print WG.Scan.Good
