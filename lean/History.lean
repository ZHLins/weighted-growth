import Mathlib.Logic.Function.Iterate
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.FreeGroup.Basic
/- Exact problem specification, independent of the rank proof.
   TheoremB names the proposition. The proof in WeightedGrowth.lean is WG.Public.theoremB.
   Matrix entries range over a field of arbitrary characteristic. -/
namespace WG.Statement
universe u
structure FieldData (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  inv : K → K
  distinct : zero ≠ one
  addAssoc : ∀ x y z, add (add x y) z = add x (add y z)
  addComm : ∀ x y, add x y = add y x
  addZero : ∀ x, add x zero = x
  addNeg : ∀ x, add x (neg x) = zero
  mulAssoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mulComm : ∀ x y, mul x y = mul y x
  mulOne : ∀ x, mul x one = x
  mulInv : ∀ x, x ≠ zero → mul x (inv x) = one
  distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

abbrev Mat (K : Type u) (d : Nat) := Fin d → Fin d → K

variable {K : Type u} {d : Nat}
noncomputable def finiteSum (F : FieldData K) : (n : Nat) → (Fin n → K) → K
  | 0,_ => F.zero
  | n+1,f => F.add (f 0) (finiteSum F n (fun i => f i.succ))

noncomputable def mm (F : FieldData K) (A B : Mat K d) : Mat K d :=
  fun i j => finiteSum F d (fun k => F.mul (A i k) (B k j))

variable {M : Type u} {s : Nat}
def value {X : Type} (mul : M → M → M) (A : X → M) : List X → Option M
  | [] => none
  | x::xs => match value mul A xs with
    | none => some (A x)
    | some z => some (mul (A x) z)

def member (mul : M → M → M) (A : Fin s → M) (z : M) :=
  ∃ w, w ≠ [] ∧ value mul A w = some z

-- Use the set of all Boolean words of length n as an index set of size 2^n.
-- Thus a ball through h*n is small iff no such distinct family fits into it.
def Small (mul : M → M → M) (A : Fin s → M) (h n : Nat) : Prop :=
  ¬ ∃ f : List Bool → List (Fin s),
    (∀ w, w.length = n → f w ≠ [] ∧ (f w).length ≤ h*n) ∧
    ∀ a b, a.length = n → b.length = n →
      value mul A (f a) = value mul A (f b) → a = b

def Subexponential (mul : M → M → M) (A : Fin s → M) : Prop :=
  ∀ h : Nat, 0 < h → ∃ N : Nat, ∀ n : Nat, N ≤ n → Small mul A h n

def NoFreePair (mul : M → M → M) (A : Fin s → M) : Prop :=
  ¬ ∃ P : Bool → M, (∀ i, member mul A (P i)) ∧
    ∀ a b : List Bool, a ≠ [] → b ≠ [] → value mul P a = value mul P b → a = b

def Identity (mul : M → M → M) (A : Fin s → M) : Prop :=
  ∃ a b : List Bool, a ≠ [] ∧ b ≠ [] ∧ a ≠ b ∧
    ∀ P : Bool → M, (∀ i, member mul A (P i)) → value mul P a = value mul P b

-- Journal Conjecture 4.4 and the identity equivalence in Theorem B.
def GrowthAlternative : Prop :=
  ∀ (K : Type u) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
    ∀ A : Fin s → Mat K d, Subexponential (mm F) A ↔ NoFreePair (mm F) A

def TheoremB : Prop :=
  ∀ (K : Type u) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
    ∀ A : Fin s → Mat K d,
      (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
      (NoFreePair (mm F) A ↔ Identity (mm F) A)

theorem identity_noFree {mul : M → M → M} {A : Fin s → M} (h : Identity mul A) :
    NoFreePair mul A := by
  obtain ⟨a,b,ha,hb,hab,law⟩ := h
  intro free
  obtain ⟨P,hP,inj⟩ := free
  exact hab (inj a b ha hb (law P hP))

variable {X : Type} {mul : M → M → M}
theorem appendValue (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (A : X → M) (w t : List X) (x y : M)
    (hx : value mul A w = some x) (hy : value mul A t = some y) :
    value mul A (w++t) = some (mul x y) := by
  induction w generalizing x with
  | nil => simp [value] at hx
  | cons a w ih =>
    rw [value] at hx
    rw [List.cons_append,value]
    cases hw : value mul A w with
    | none =>
      rw [hw] at hx
      simp at hx
      subst x
      cases w with
      | nil => simp [hy]
      | cons b l =>
        rw [value] at hw
        split at hw <;> contradiction
    | some z =>
      rw [hw] at hx
      simp at hx
      subst x
      rw [ih z hw]
      simp [assoc]

noncomputable def substitute (b : Bool → List X) : List Bool → List X
  | [] => []
  | i::w => b i ++ substitute b w

theorem sub_noFree {A : Fin s → M}
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (slow : Subexponential mul A) : NoFreePair mul A := by
  intro free
  obtain ⟨P,hP,inj⟩ := free
  obtain ⟨a,ha,hva⟩ := hP false
  obtain ⟨b,hb,hvb⟩ := hP true
  let f : Bool → List (Fin s) := fun i => if i then b else a
  let h := a.length + b.length + 1
  have hval : ∀ i, value mul A (f i) = some (P i) := by
    intro i
    cases i
    · exact hva
    · exact hvb
  have bound : ∀ w, (substitute f w).length ≤ h*w.length := by
    intro w
    induction w with
    | nil => simp [substitute]
    | cons i t ih =>
      have hf : (f i).length ≤ h := by cases i <;> simp [f,h] <;> omega
      rw [substitute,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  have substVal : ∀ w, w ≠ [] → ∃ z, value mul P w = some z ∧
      value mul A (substitute f w) = some z := by
    intro w
    induction w with
    | nil => intro e; exact False.elim (e rfl)
    | cons i t ih =>
      intro _
      by_cases ht : t = []
      · subst t
        exact ⟨P i,rfl,by rw [substitute,substitute,List.append_nil,hval]⟩
      · obtain ⟨z,hz,hs⟩ := ih ht
        exact ⟨mul (P i) z,by rw [value,hz],
          appendValue assoc A _ _ _ _ (hval i) hs⟩
  obtain ⟨N,hN⟩ := slow h (by unfold h;omega)
  apply hN (N+1) (by omega)
  refine ⟨substitute f,?_,?_⟩
  · intro w hw
    have ne : w ≠ [] := by intro e; subst w; simp at hw
    obtain ⟨z,_,hz⟩ := substVal w ne
    refine ⟨?_,hw ▸ bound w⟩
    intro e
    rw [e,value] at hz
    contradiction
  · intro u v hu hv same
    have nu : u ≠ [] := by intro e; subst u; simp at hu
    have nv : v ≠ [] := by intro e; subst v; simp at hv
    obtain ⟨x,hx,hu'⟩ := substVal u nu
    obtain ⟨y,hy,hv'⟩ := substVal v nv
    apply inj u v nu nv
    rw [hx,hy,← hu',← hv',same]

end WG.Statement

namespace WG.Extension
variable {T G : Type}
inductive Ext (T G : Type)
  | out (t : T)
  | box (a : T) (g : G) (b : T)


def times (m : T → T → T) (p : G → G → G) (f : T → G) :
    Ext T G → Ext T G → Ext T G
  | Ext.out a, Ext.out b => Ext.out (m a b)
  | Ext.out t, Ext.box a g b => Ext.box (m t a) g b
  | Ext.box a g b, Ext.out t => Ext.box a g (m b t)
  | Ext.box a g b, Ext.box c h d => Ext.box a (p (p g (f (m b c))) h) d

theorem associative (m : T → T → T) (p : G → G → G) (f : T → G)
    (hm : ∀ a b c, m (m a b) c = m a (m b c))
    (hp : ∀ a b c, p (p a b) c = p a (p b c)) (x y z : Ext T G) :
    times m p f (times m p f x y) z = times m p f x (times m p f y z) := by
  cases x <;> cases y <;> cases z <;> simp [times,hm,hp]

def Factor {X : Type} (u w : List X) := ∃ a b, w = a ++ u ++ b

theorem forbiddenIdeal {X : Type} (language : List X → Prop)
    (closed : ∀ u w, language w → Factor u w → language u)
    (a u b : List X) (forbidden : ¬ language u) : ¬ language (a ++ u ++ b) :=
  fun hx => forbidden (closed _ _ hx ⟨a,b,rfl⟩)

theorem padded (n i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) :
    max i (n+1-i) ≤ n ∧ i+(n+1-i) = n+1 := by omega

end WG.Extension

namespace WG.Statement
universe u v
variable {K M : Type u} {s : Nat}
def Listed (X : Type u) : Prop := ∃ l : List X, ∀ x : X, x ∈ l

theorem functionsListed {X : Type v} {Y : Type u}
    (fx : Listed X) (fy : Listed Y) (y0 : Y) : Listed (X → Y) := by
  classical
  obtain ⟨xs,hx⟩ := fx
  obtain ⟨ys,hy⟩ := fy
  have build : ∀ t : List X, ∃ l : List (X → Y), ∀ f : X → Y,
      ∃ g ∈ l, ∀ i ∈ t, g i = f i := by
    intro t
    induction t with
    | nil => exact ⟨[fun _ => y0],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
    | cons x t ih =>
      obtain ⟨l,hl⟩ := ih
      let patch := fun (g : X → Y) y i => if i = x then y else g i
      refine ⟨l.flatMap (fun g => ys.map (patch g)),?_⟩
      intro f
      obtain ⟨g,hg,eq⟩ := hl f
      refine ⟨patch g (f x),List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨_,hy (f x),rfl⟩⟩,?_⟩
      intro i hi
      by_cases e : i = x
      · simp [patch,e]
      · have it := (List.mem_cons.mp hi).resolve_left e
        simp [patch,e,eq i it]
  obtain ⟨l,hl⟩ := build xs
  refine ⟨l,?_⟩
  intro f
  obtain ⟨g,hg,eq⟩ := hl f
  have e : g = f := funext (fun i => eq i (hx i))
  exact e ▸ hg

theorem finListed (n : Nat) : Listed (Fin n) :=
  ⟨List.finRange n,fun i => by simp⟩

theorem sizeBound (l : List M) (f : Nat → M) (n : Nat)
    (mem : ∀ i, i < n → f i ∈ l)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ l.length := by
  classical
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    have hn := mem n (by omega)
    have sub : ∀ i, i < n → f i ∈ l.erase (f n) := by
      intro i hi
      have ne : f i ≠ f n := fun e => (Nat.ne_of_lt hi) (inj i n (by omega) (by omega) e)
      exact (List.mem_erase_of_ne ne).mpr (mem i (by omega))
    have h := ih _ sub (fun i j hi hj => inj i j (by omega) (by omega))
    rw [List.length_erase_of_mem hn] at h
    have hl : l ≠ [] := by intro e; rw [e] at hn; cases hn
    have hp := List.length_pos_iff.mpr hl
    omega

def bits : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,i => decide (i%2 = 1) :: bits n (i/2)

theorem bits_len (n i : Nat) : (bits n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [bits,ih]

theorem bits_inj (n i j : Nat) (hi : i < 2^n) (hj : j < 2^n)
    (eq : bits n i = bits n j) : i = j := by
  induction n generalizing i j with
  | zero => simp at hi hj; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hi hj
    rw [bits,bits,List.cons.injEq] at eq
    have e := ih (i/2) (j/2) (by omega) (by omega) eq.2
    have par := eq.1
    by_cases p : i%2 = 1
    · have h : j%2 = 1 := by simpa [p] using par
      omega
    · have h : j%2 ≠ 1 := by simpa [p] using par
      omega

theorem small_cover (m : M → M → M) (A : Fin s → M) (h n : Nat)
    (C : List (Option M)) (len : C.length < 2^n)
    (mem : ∀ w, w ≠ [] → w.length ≤ h*n → value m A w ∈ C) :
    Small m A h n := by
  rintro ⟨f,hf,inj⟩
  have bound : 2^n ≤ C.length := by
    apply sizeBound C (fun i => value m A (f (bits n i)))
    · intro i _
      exact mem _ (hf _ (bits_len n i)).1 (hf _ (bits_len n i)).2
    · intro i j hi hj eq
      exact bits_inj n i j hi hj (inj _ _ (bits_len n i) (bits_len n j) eq)
  omega

theorem optListed (fM : Listed M) : Listed (Option M) := by
  obtain ⟨l,h⟩ := fM
  refine ⟨none :: l.map some,?_⟩
  intro x
  cases x with
  | none => simp
  | some y => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,h y,rfl⟩))

theorem listedSlow (m : M → M → M) (A : Fin s → M) (fM : Listed M) :
    Subexponential m A := by
  obtain ⟨l,hl⟩ := optListed fM
  intro h _
  refine ⟨l.length,?_⟩
  intro n hn
  have big : n < 2^n := by
    clear hn
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  exact small_cover m A h n l (by omega) (fun _ _ _ => hl _)

theorem listedIdentity (m : M → M → M) (A : Fin s → M) (fM : Listed M) :
    Identity m A := by
  obtain ⟨l,hl⟩ := functionsListed fM (optListed fM) none
  let w := fun n : Nat => List.replicate (n+1) false
  let f := fun (i : Nat) (z : M) => value m (fun _ : Bool => z) (w i)
  have dep : ∃ i j, i ≠ j ∧ f i = f j := by
    by_cases e : ∃ i j, i ≠ j ∧ f i = f j
    · exact e
    · have h := sizeBound l f (l.length+1) (fun _ _ => hl _) (by
        intro i j _ _ eq
        by_cases b : i = j
        · exact b
        · exact False.elim (e ⟨i,j,b,eq⟩))
      omega
  obtain ⟨i,j,ne,eq⟩ := dep
  have pos : ∀ n, w n ≠ [] := by
    intro n h
    have e := congrArg List.length h
    simp [w] at e
  refine ⟨w i,w j,pos i,pos j,?_,?_⟩
  · intro h
    have e := congrArg List.length h
    simp [w] at e
    exact ne e
  · intro P _
    have h : ∀ n, value m P (List.replicate n false) =
        value m (fun _ : Bool => P false) (List.replicate n false) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,value,value,ih]
    exact (h (i+1)).trans ((congrFun eq (P false)).trans (h (j+1)).symm)

theorem theoremB_finite (F : FieldData K) (finiteK : Listed K) (d s : Nat)
    (A : Fin s → Mat K d) :
    (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
    (NoFreePair (mm F) A ↔ Identity (mm F) A) := by
  have fM : Listed (Mat K d) :=
    functionsListed (finListed d) (functionsListed (finListed d) finiteK F.zero) (fun _ => F.zero)
  have law := listedIdentity (mm F) A fM
  have slow := listedSlow (mm F) A fM
  exact ⟨⟨fun _ => identity_noFree law,fun _ => slow⟩,⟨fun _ => law,identity_noFree⟩⟩

end WG.Statement

namespace WG.Statement
universe u
variable {K : Type u} (F : FieldData K)
theorem zeroMul (a : K) : F.mul a F.zero = F.zero := by
  let b := F.mul a F.zero
  have h : F.add b b = b := by
    unfold b
    rw [← F.distrib, F.addZero]
  have h' := congrArg (fun z => F.add z (F.neg b)) h
  change F.add (F.add b b) (F.neg b) = F.add b (F.neg b) at h'
  rw [F.addAssoc,F.addNeg,F.addZero] at h'
  exact h'

theorem sumMul (a : K) (n : Nat) (f : Fin n → K) :
    F.mul a (finiteSum F n f) = finiteSum F n (fun i => F.mul a (f i)) := by
  induction n with
  | zero => exact zeroMul F a
  | succ n ih => rw [finiteSum,F.distrib,ih,finiteSum]

theorem mulSum (a : K) (n : Nat) (f : Fin n → K) :
    F.mul (finiteSum F n f) a = finiteSum F n (fun i => F.mul (f i) a) := by
  rw [F.mulComm,sumMul]
  exact congrArg (finiteSum F n) (funext (fun i => F.mulComm _ _))

theorem sumAdd (n : Nat) (f g : Fin n → K) :
    finiteSum F n (fun i => F.add (f i) (g i)) = F.add (finiteSum F n f) (finiteSum F n g) := by
  induction n with
  | zero => exact (F.addZero _).symm
  | succ n ih =>
    rw [finiteSum,finiteSum,finiteSum,ih,F.addAssoc,F.addAssoc]
    rw [← F.addAssoc (g 0),F.addComm (g 0),F.addAssoc]

theorem sumZero (n : Nat) : finiteSum F n (fun _ => F.zero) = F.zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [finiteSum,ih,F.addZero]

theorem commuteSum (n k : Nat) (f : Fin n → Fin k → K) :
    finiteSum F n (fun i => finiteSum F k (f i)) =
    finiteSum F k (fun j => finiteSum F n (fun i => f i j)) := by
  induction n with
  | zero => exact (sumZero F k).symm
  | succ n ih =>
    rw [finiteSum,ih,← sumAdd]
    rfl

theorem mm_assoc {d : Nat} (a b c : Mat K d) :
    mm F (mm F a b) c = mm F a (mm F b c) := by
  funext i j
  unfold mm
  simp only [mulSum,sumMul,F.mulAssoc]
  exact commuteSum F d d (fun k l => F.mul (a i l) (F.mul (b l k) (c k j)))

theorem matrix_slow_noFree {d s : Nat} {A : Fin s → Mat K d}
    (h : Subexponential (mm F) A) : NoFreePair (mm F) A := sub_noFree (mm_assoc F) h

-- Even for an infinite field, a finite set of actual positive products suffices.
variable {M : Type u} {s : Nat}
theorem closedFinite (m : M → M → M) (A : Fin s → M)
    (l : List M) (inL : ∀ x, member m A x → x ∈ l) : Subexponential m A := by
  intro h _
  refine ⟨l.length+1,?_⟩
  intro n hn
  have big : n < 2^n := by
    clear hn
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ];omega
  apply small_cover m A h n (none :: l.map some) (by simp;omega)
  intro w hw _
  cases e : value m A w with
  | none => simp
  | some z => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨z,inL z ⟨w,hw,e⟩,rfl⟩))

end WG.Statement

namespace WG.Statement
universe u
variable {M : Type u} {s : Nat}
theorem powDominates (s h : Nat) : ∃ N, ∀ n : Nat, N ≤ n → (h*n+1)^s < 2^n := by
  have sq : ∀ n : Nat, 4 ≤ n → n*n ≤ 2^n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : n = 3
      · subst n; decide
      have hn : 4 ≤ n := by omega
      have prev := ih hn
      have hn2 := Nat.mul_le_mul_right n hn
      rw [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  induction s generalizing h with
  | zero =>
    refine ⟨1,?_⟩
    intro n hn
    have g : n < 2^n := by
      clear hn
      induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ];omega
    rw [Nat.pow_zero];omega
  | succ s ih =>
    obtain ⟨N,hN⟩ := ih (h*3)
    refine ⟨2*(N+h*3+5),?_⟩
    intro n hn
    let k := n/2
    have nk : n ≤ 3*k := by unfold k;omega
    have hnk : h*n+1 ≤ h*3*k+1 := by
      rw [Nat.mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ nk) _
    have hsq := sq k (by unfold k;omega)
    have hk : h*3+2 ≤ k := by unfold k;omega
    have hb := Nat.mul_le_mul_right k hk
    rw [Nat.add_mul] at hb
    have u : (h*n+1)^s < 2^k :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hnk s) (hN k (by unfold k;omega))
    have v : h*n+1 < 2^k := by
      have hpos : 4 ≤ k := by unfold k;omega
      omega
    rw [Nat.pow_succ]
    have w := Nat.mul_lt_mul_of_lt_of_lt u v
    rw [← Nat.pow_add] at w
    exact Nat.lt_of_lt_of_le w (Nat.pow_le_pow_right (by decide) (by unfold k;omega))

def push (m : M → M → M) (a : M) : Option M → Option M
  | none => some a
  | some b => some (m a b)

def reps (f : Option M → Option M) : Nat → Option M → Option M
  | 0,z => z
  | n+1,z => f (reps f n z)

noncomputable def poly (m : M → M → M) (n : Nat) : List M → List (Option M)
  | [] => [none]
  | a::l => (List.range (n+1)).flatMap (fun j => (poly m n l).map (reps (push m a) j))

theorem poly_size (m : M → M → M) (n : Nat) (l : List M) :
    (poly m n l).length = (n+1)^l.length := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    have count : ∀ js : List Nat,
        (js.flatMap (fun j => (poly m n l).map (reps (push m a) j))).length =
          js.length * (poly m n l).length := by
      intro js
      induction js with
      | nil => simp
      | cons j js h =>
        rw [List.flatMap_cons,List.length_append,List.length_map,h,List.length_cons,
          Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [poly,count,List.length_range,ih,List.length_cons,Nat.pow_succ,Nat.mul_comm]

theorem poly_in {m : M → M → M} {n : Nat} {a : M} {l : List M} {z : Option M} {j : Nat}
    (h : j ≤ n) (hz : z ∈ poly m n l) :
    reps (push m a) j z ∈ poly m n (a::l) := by
  rw [poly]
  exact List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨_,hz,rfl⟩⟩

theorem poly_base (m : M → M → M) (n : Nat) (l : List M) : none ∈ poly m n l := by
  induction l with
  | nil => simp [poly]
  | cons a l ih => exact poly_in (j:=0) (Nat.zero_le n) ih

theorem poly_step (m : M → M → M) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (comm : ∀ a b, m a b = m b a) (n : Nat) (l : List M) (z : Option M)
    (hz : z ∈ poly m n l) :
    z ∈ poly m (n+1) l ∧ ∀ b ∈ l, push m b z ∈ poly m (n+1) l := by
  induction l generalizing z with
  | nil => simp [poly] at hz ⊢; exact hz
  | cons a l ih =>
    rw [poly,List.mem_flatMap] at hz
    obtain ⟨j,hj,hz⟩ := hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    have h := ih u hu
    have q := List.mem_range.mp hj
    refine ⟨poly_in (by omega) h.1,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with e|e
    · subst b
      exact poly_in (j:=j+1) (by omega) h.1
    · have swap : ∀ v, push m b (push m a v) = push m a (push m b v) := by
        intro v
        cases v with
        | none => simp [push,comm a b]
        | some c => simp only [push,← assoc,comm b a]
      have mv : ∀ i, push m b (reps (push m a) i u) = reps (push m a) i (push m b u) := by
        intro i
        induction i with
        | zero => rfl
        | succ i hi => rw [reps,swap,hi,reps]
      rw [mv]
      exact poly_in (by omega) (h.2 b e)

theorem commSlow (m : M → M → M) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (comm : ∀ a b, m a b = m b a) (A : Fin s → M) : Subexponential m A := by
  obtain ⟨l,hl⟩ := finListed s
  let L := l.map A
  have fits : ∀ n w, List.length w ≤ n → value m A w ∈ poly m n L := by
    intro n
    induction n with
    | zero =>
      intro w hw
      cases w with
      | nil => exact poly_base _ _ _
      | cons i w => simp at hw
    | succ n ih =>
      intro w hw
      cases w with
      | nil => exact poly_base _ _ _
      | cons i w =>
        have step := (poly_step m assoc comm n L _ (ih w (by simpa using hw))).2 (A i)
          (List.mem_map.mpr ⟨i,hl i,rfl⟩)
        rw [value]
        cases h : value m A w <;> rw [h] at step <;> exact step
  intro h _
  obtain ⟨N,b⟩ := powDominates L.length h
  exact ⟨N,fun n hn => small_cover m A h n (poly m (h*n) L)
    (by rw [poly_size];exact b n hn) (fun w _ hw => fits _ w hw)⟩

theorem commB (m : M → M → M) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (comm : ∀ a b, m a b = m b a) (A : Fin s → M) :
    (Subexponential m A ↔ NoFreePair m A) ∧ (NoFreePair m A ↔ Identity m A) := by
  have id : Identity m A := by
    refine ⟨[false,true],[true,false],by decide,by decide,by decide,?_⟩
    intro P _
    exact congrArg some (comm (P false) (P true))
  exact ⟨⟨sub_noFree assoc,fun _ => commSlow m assoc comm A⟩,
    ⟨fun _ => id,identity_noFree⟩⟩

theorem theoremB_dim_one {K : Type u} (F : FieldData K) (A : Fin s → Mat K 1) :
    (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
    (NoFreePair (mm F) A ↔ Identity (mm F) A) := by
  apply commB (mm F) (mm_assoc F) _ A
  intro a b
  funext i j
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i;subst j
  simp [mm,finiteSum,F.addZero,F.mulComm]
end WG.Statement


namespace WG.Rank
universe z

-- Each finite list of crossings is indexed by 0,...,m-1. The ambient type
-- V is unrestricted. "forward" is reachability along the original path.
structure Crossings (V : Type z) (m : Nat) where
  edge : V → V → Prop
  reach : V → V → Prop
  step : ∀ a b, edge a b → reach a b
  trans : ∀ a b c, reach a b → reach b c → reach a c
  src : Nat → V
  dst : Nat → V
  cross : ∀ i, i < m → edge (src i) (dst i)
  strict : ∀ i, i < m → ¬ reach (dst i) (src i)
  forward : ∀ i j, i < j → j < m → reach (dst i) (src j)

variable {V : Type z} {m : Nat}
theorem noBack (p : Crossings V m) (i j : Nat) (gap : i+1 < j) (hj : j < m) :
    ¬ p.edge (p.src j) (p.dst i) := by
  intro back
  have a := p.forward (i+1) j gap hj
  have b := p.forward i (i+1) (by omega) (by omega)
  exact p.strict (i+1) (by omega) (p.trans _ _ _ a (p.trans _ _ _ (p.step _ _ back) b))

-- Span by finite sums and scalar multiples, without any choice of basis.
inductive Span {W K : Type z} (zero : W) (add : W → W → W) (smul : K → W → W)
    (v : Nat → W) (n : Nat) : W → Prop
  | base : Span zero add smul v n zero
  | gen (i : Nat) (h : i < n) : Span zero add smul v n (v i)
  | plus {a b} : Span zero add smul v n a → Span zero add smul v n b →
       Span zero add smul v n (add a b)
  | scale (k : K) {a} : Span zero add smul v n a → Span zero add smul v n (smul k a)

-- The inputs below isolate the Cauchy-Binet/dimension obligations.
-- W is the space of r-minors and null a is the kernel of the row for a.
structure MinorModel (V W K : Type z) (edge : V → V → Prop) (q : Nat) where
  zero : W
  add : W → W → W
  smul : K → W → W
  col : V → W
  null : V → W → Prop
  criterion : ∀ a b, null a (col b) ↔ ¬ edge a b
  base : ∀ a, null a zero
  plus : ∀ a x y, null a x → null a y → null a (add x y)
  scale : ∀ a k x, null a x → null a (smul k x)
  dim : ∀ v : Nat → W, ∃ j, j ≤ q ∧ Span zero add smul v j (v j)

theorem crossings_le {W K : Type z} {q : Nat} (p : Crossings V m)
    (F : MinorModel V W K p.edge q) : m ≤ 2*q := by
  by_cases big : 2*q < m
  · let v := fun i => F.col (p.dst (2*i))
    obtain ⟨j,hj,hdep⟩ := F.dim v
    have hjm : 2*j < m := by omega
    have hn : ∀ w, Span F.zero F.add F.smul v j w → F.null (p.src (2*j)) w := by
      intro w hw
      induction hw with
      | base => exact F.base _
      | gen i hi => exact (F.criterion _ _).mpr (noBack p (2*i) (2*j) (by omega) hjm)
      | plus _ _ ha hb => exact F.plus _ _ _ ha hb
      | scale k _ h => exact F.scale _ k _ h
    exact False.elim (((F.criterion _ _).mp (hn _ hdep)) (p.cross _ hjm))
  · omega

-- Finite lists may have duplicate values. Count all strings with a fixed
-- number of slots after padding shorter lists with the identity.
variable {M : Type z}
noncomputable def expand (mul : M → M → M) (A B : List M) : List M :=
  A.flatMap (fun a => B.map (mul a))

theorem expand_size (mul : M → M → M) (A B : List M) :
    (expand mul A B).length = A.length * B.length := by
  induction A with
  | nil => simp [expand]
  | cons a t ih =>
    unfold expand at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

noncomputable def slots (mul : M → M → M) (A tail : List M) : Nat → List M
  | 0 => tail
  | k+1 => expand mul A (slots mul A tail k)

theorem slots_size (mul : M → M → M) (A tail : List M) (k : Nat) :
    (slots mul A tail k).length = A.length^k * tail.length := by
  induction k with
  | zero => simp [slots]
  | succ k ih =>
    rw [slots,expand_size,ih,Nat.pow_succ,Nat.mul_comm (A.length^k) A.length,Nat.mul_assoc]

def combine (mul : M → M → M) (t : M) : List M → M
  | [] => t
  | a::w => mul a (combine mul t w)

theorem covers (mul : M → M → M) (e : M) (he : ∀ z, mul e z = z)
    (A tail : List M) (t : M) (ht : t ∈ tail) (k : Nat) (w : List M)
    (hw : ∀ x ∈ w, x ∈ A) (hk : w.length ≤ k) :
    combine mul t w ∈ slots mul (e::A) tail k := by
  induction k generalizing w with
  | zero =>
    cases w with
    | nil => exact ht
    | cons a w => simp at hk
  | succ k ih =>
    rw [slots,expand,List.mem_flatMap]
    cases w with
    | nil =>
      exact ⟨e,by simp,List.mem_map.mpr ⟨t,ih [] (by simp) (by simp),he t⟩⟩
    | cons a w =>
      have h := ih w (fun x hx => hw x (by simp [hx])) (by simp at hk; exact hk)
      exact ⟨a, List.mem_cons.mpr (.inr (hw a (by simp))),
        List.mem_map.mpr ⟨_,h,rfl⟩⟩

-- The cardinal part of the rank induction. A consists of whole segments.
theorem rankStep {W K : Type z} {q : Nat} (p : Crossings V m)
    (F : MinorModel V W K p.edge q)
    (mul : M → M → M) (e : M) (he : ∀ z, mul e z = z)
    (A tail : List M) (t : M) (ht : t ∈ tail) (w : List M)
    (hw : ∀ x ∈ w, x ∈ A) (hwlen : w.length = m+1) :
    combine mul t w ∈ slots mul (e::A) tail (2*q+1) ∧
    (slots mul (e::A) tail (2*q+1)).length = (A.length+1)^(2*q+1) * tail.length := by
  have bound := crossings_le p F
  exact ⟨covers mul e he A tail t ht _ w hw (by omega),slots_size _ _ _ _⟩

theorem telescope (mul : M → M → M) (one : M)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (left : ∀ a, mul one a = a) (a u b v c w : M) (cancel : mul b v = one) :
    mul (mul a (mul u b)) (mul v (mul c w)) = mul a (mul (mul u c) w) := by
  rw [assoc,assoc,← assoc b v,cancel,left,assoc u c]

end WG.Rank


namespace WG.Law
universe z
variable {M : Type z}

-- pow a k means a^(k+1), so neither a zero power nor an ambient unit is used.
def pow (m : M → M → M) (a : M) : Nat → M
  | 0 => a
  | k+1 => m (pow m a k) a

def swaps (m : M → M → M) : Nat → M → M → M × M
  | 0,x,y => (x,y)
  | k+1,x,y => swaps m k (m x y) (m y x)

def round (m : M → M → M) (d k : Nat) (x y : M) :=
  swaps m d (pow m (m (m x x) x) k) (pow m (m (m x y) x) k)

def law (m : M → M → M) (d k : Nat) : Nat → M → M → M × M
  | 0,x,y => (x,y)
  | n+1,x,y => law m d k n (round m d k x y).1 (round m d k x y).2

-- A multiplicatively closed chart, with a central filtration C_i = gamma_(i+1).
-- move is h*x = (x*h)*[h,x]. No inverse outside the chart is assumed.
structure Chart (m : M → M → M) (d : Nat) (p q : M) where
  inside : M → Prop
  C : Nat → M → Prop
  first : inside p
  second : inside q
  closed : ∀ a b, inside a → inside b → inside (m a b)
  start : ∃ h, C 0 h ∧ m p h = q
  move : ∀ i h a, C i h → inside a → ∃ z, C (i+1) z ∧ m h a = m (m a h) z
  last : ∀ h a, C d h → inside a → m a h = a

theorem advance {m : M → M → M} {d : Nat} {p q : M}
    (assoc : ∀ a b c, m (m a b) c = m a (m b c)) (F : Chart m d p q) :
    (swaps m d p q).1 = (swaps m d p q).2 := by
  have aux : ∀ n i a b h, i+n = d → F.inside a → F.inside b → F.C i h →
      m a h = b → (swaps m n a b).1 = (swaps m n a b).2 := by
    intro n
    induction n with
    | zero =>
      intro i a b h e ha hb hh eq
      have ei : i = d := by omega
      subst i
      exact (F.last h a hh ha).symm.trans eq
    | succ n ih =>
      intro i a b h e ha hb hh eq
      obtain ⟨z,hz,hmove⟩ := F.move i h a hh ha
      rw [swaps]
      apply ih (i+1) _ _ z (by omega) (F.closed _ _ ha hb) (F.closed _ _ hb ha) hz
      rw [← eq,assoc a h a,hmove,assoc a (m a h)]
  obtain ⟨h,hc,he⟩ := F.start
  exact aux d 0 p q h (by omega) F.first F.second hc he

structure Model (m : M → M → M) (d k : Nat) where
  rank : M → Nat
  bound : ∀ x, rank x ≤ d
  zero : ∀ x y, rank x = 0 → rank y = 0 → x = y
  leL : ∀ a b, rank (m a b) ≤ rank a
  leR : ∀ a b, rank (m a b) ≤ rank b
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  eligible : M → Prop
  mem_mul : ∀ x y, eligible x → eligible y → eligible (m x y)
  stable : ∀ x y, eligible x → eligible y → 0 < rank x → rank (m (m x x) x) = rank x →
    rank (m (m x y) x) = rank x →
    Chart m d (pow m (m (m x x) x) k) (pow m (m (m x y) x) k)

variable {m : M → M → M} {d k : Nat}
theorem powBound (F : Model m d k) (a : M) (n : Nat) :
    F.rank (pow m a n) ≤ F.rank a := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ n => exact F.leR _ _

theorem swapBound (F : Model m d k) (b n : Nat) (a c : M)
    (h : F.rank a ≤ b ∧ F.rank c ≤ b) :
    F.rank (swaps m n a c).1 ≤ b ∧ F.rank (swaps m n a c).2 ≤ b := by
  induction n generalizing a c with
  | zero => exact h
  | succ n ih =>
    exact ih (m a c) (m c a)
      ⟨Nat.le_trans (F.leL a c) h.1,Nat.le_trans (F.leL c a) h.2⟩

theorem diagonal (m : M → M → M) (d k n : Nat) (a : M) :
    (law m d k n a a).1 = (law m d k n a a).2 := by
  have same : ∀ j u, (swaps m j u u).1 = (swaps m j u u).2 := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih => intro u; exact ih (m u u)
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h : (round m d k a a).1 = (round m d k a a).2 := same _ _
    rw [law,h]
    exact ih _

theorem round_mem (F : Model m d k) (x y : M) (hx : F.eligible x) (hy : F.eligible y) :
    F.eligible (round m d k x y).1 ∧ F.eligible (round m d k x y).2 := by
  have hp : ∀ i u, F.eligible u → F.eligible (pow m u i) := by
    intro i u hu
    induction i with
    | zero => exact hu
    | succ i ih => exact F.mem_mul _ _ ih hu
  have hs : ∀ j a b, F.eligible a → F.eligible b →
      F.eligible (swaps m j a b).1 ∧ F.eligible (swaps m j a b).2 := by
    intro j
    induction j with
    | zero => intro a b ha hb; exact ⟨ha,hb⟩
    | succ j ih =>
      intro a b ha hb
      exact ih _ _ (F.mem_mul _ _ ha hb) (F.mem_mul _ _ hb ha)
  exact hs d _ _ (hp k _ (F.mem_mul _ _ (F.mem_mul _ _ hx hx) hx))
    (hp k _ (F.mem_mul _ _ (F.mem_mul _ _ hx hy) hx))

theorem uniform (F : Model m d k) (hd : 0 < d) (x y : M)
    (hx : F.eligible x) (hy : F.eligible y) :
    (law m d k d x y).1 = (law m d k d x y).2 := by
  have aux : ∀ n a b, F.eligible a → F.eligible b → F.rank a ≤ n → F.rank b ≤ n →
      (law m d k n a b).1 = (law m d k n a b).2 := by
    intro n
    induction n with
    | zero =>
      intro a b ea eb ha hb
      exact F.zero a b (by omega) (by omega)
    | succ n ih =>
      intro a b ea eb ha hb
      rw [law]
      by_cases stable : 0 < F.rank a ∧ F.rank (m (m a a) a) = F.rank a ∧
          F.rank (m (m a b) a) = F.rank a
      · have h : (round m d k a b).1 = (round m d k a b).2 :=
          advance F.assoc (F.stable a b ea eb stable.1 stable.2.1 stable.2.2)
        rw [h]
        exact diagonal _ _ _ _ _
      · have ha1 := F.leR (m a a) a
        have ha2 := F.leR (m a b) a
        have h1 := powBound F (m (m a a) a) k
        have h2 := powBound F (m (m a b) a) k
        have drop : ∀ u v, F.rank u ≤ F.rank (m (m a a) a) →
            F.rank v ≤ F.rank (m (m a b) a) →
            F.rank (swaps m d u v).1 ≤ n ∧ F.rank (swaps m d u v).2 ≤ n := by
          intro u v hu hv
          have first : F.rank (m u v) ≤ n ∧ F.rank (m v u) ≤ n := by
            have f := F.leL u v
            have g := F.leR u v
            have l := F.leL v u
            have r := F.leR v u
            omega
          have ed : swaps m d u v = swaps m (d-1) (m u v) (m v u) := by
            cases d with
            | zero => omega
            | succ l => rfl
          rw [ed]
          exact swapBound F n (d-1) (m u v) (m v u) first
        have mem := round_mem F a b ea eb
        exact ih _ _ mem.1 mem.2 (drop _ _ h1 h2).1 (drop _ _ h1 h2).2
  exact aux d x y hx hy (F.bound x) (F.bound y)

end WG.Law

namespace WG.Law
universe z
-- Certification that the recursively produced words really differ.
-- This part concerns syntax. No cancellation in the matrix semigroup is used.
def Apart (w z : List Bool) : Prop := w.length = z.length ∧ w ≠ z ∧ w ≠ [] ∧ z ≠ []

theorem prefixEq (a b u v : List Bool) (h : a.length = b.length)
    (e : a ++ u = b ++ v) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons i a ih =>
    cases b with
    | nil => simp at h
    | cons j b =>
      simp only [List.cons_append,List.cons.injEq] at e
      rw [e.1, ih b (by simpa using h) e.2]

theorem apartAppend {a b u v : List Bool} (h : Apart a b)
    (len : u.length = v.length) : Apart (a++u) (b++v) := by
  obtain ⟨l,ne,ha,hb⟩ := h
  exact ⟨by simp [l,len],fun e => ne (prefixEq _ _ _ _ l e),by simp [ha],by simp [hb]⟩

theorem apartPow {a b : List Bool} (h : Apart a b) (k : Nat) :
    Apart (pow (· ++ ·) a k) (pow (· ++ ·) b k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact apartAppend ih h.1

theorem apartSwaps (d : Nat) (x y : List Bool) (h : Apart x y) :
    Apart (swaps (· ++ ·) d x y).1 (swaps (· ++ ·) d x y).2 := by
  induction d generalizing x y with
  | zero => exact h
  | succ d ih => exact ih _ _ (apartAppend h h.1.symm)

theorem apartLaw (d k n : Nat) (x y : List Bool) (h : Apart x y) :
    Apart (law (· ++ ·) d k n x y).1 (law (· ++ ·) d k n x y).2 := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    have b : Apart (x++x) (x++y) := by
      obtain ⟨l,ne,hx,hy⟩ := h
      exact ⟨by simp [l],by simp [ne],by simp [hx],by simp [hx]⟩
    exact ih _ _ (apartSwaps d _ _ (apartPow (apartAppend (u:=x) (v:=x) b rfl) k))

theorem syntaxDistinct (d k : Nat) :
    Apart (law (· ++ ·) d k d [false] [true]).1 (law (· ++ ·) d k d [false] [true]).2 :=
  apartLaw _ _ _ _ _ (by simp [Apart])

end WG.Law

namespace WG.Sandwich
universe z
-- For maps of finite-dimensional vector spaces, inclusion and equality
-- of rank give the hypotheses revImage and revKernel below.
variable {V : Type z}
def Image (u : V → V) (y : V) := ∃ x, u x = y
def Kernel (o : V) (u : V → V) (x : V) := u x = o

theorem sameSpaces (u v : V → V) (o : V) (u0 : u o = o) (v0 : v o = o)
    (revImage : ∀ y, Image u y → Image (fun x => u (v (u x))) y)
    (revKernel : ∀ x, u (v (u x)) = o → u x = o) :
    (∀ y, Image (fun x => u (v (u x))) y ↔ Image u y) ∧
    (∀ x, Kernel o (fun x => u (v (u x))) x ↔ Kernel o u x) := by
  constructor
  · intro y
    refine ⟨?_,revImage y⟩
    rintro ⟨x,hx⟩
    exact ⟨v (u x),hx⟩
  · intro x
    refine ⟨revKernel x,?_⟩
    intro h
    unfold Kernel at h ⊢
    change u (v (u x)) = o
    rw [h,v0,u0]

theorem complementary (u : V → V) (o : V) (u0 : u o = o)
    (revImage : ∀ y, Image u y → Image (fun x => u (u (u x))) y)
    (revKernel : ∀ x, u (u (u x)) = o → u x = o)
    (sub : V → V → V) (lin : ∀ a b, u (sub a b) = sub (u a) (u b))
    (self : ∀ a, sub a a = o) :
    (∀ y, Image u y → Kernel o u y → y = o) ∧
    (∀ a, ∃ b, Image u b ∧ Kernel o u (sub a b)) := by
  constructor
  · rintro y ⟨x,rfl⟩ h
    apply revKernel
    change u (u x) = o at h
    rw [h,u0]
  · intro a
    obtain ⟨x,hx⟩ := revImage (u a) ⟨a,rfl⟩
    refine ⟨u (u x),⟨u x,rfl⟩,?_⟩
    change u (u (u x)) = u a at hx
    unfold Kernel
    rw [lin,hx,self]
end WG.Sandwich

namespace WG.Law
universe z
variable {M : Type z} {m : M → M → M}
-- Any evaluation respecting concatenation intertwines the word operation.
-- The empty word can be evaluated in the ambient matrix monoid.
theorem evalLaw (ev : List Bool → M)
    (hm : ∀ x y : List Bool, ev (x++y) = m (ev x) (ev y)) (d k n : Nat)
    (x y : List Bool) :
    Prod.map ev ev (law (· ++ ·) d k n x y) = law m d k n (ev x) (ev y) := by
  have hp : ∀ i w, ev (pow (· ++ ·) w i) = pow m (ev w) i := by
    intro i w
    induction i with
    | zero => rfl
    | succ i ih => rw [pow,hm,ih,pow]
  have hs : ∀ i a b, Prod.map ev ev (swaps (· ++ ·) i a b) =
      swaps m i (ev a) (ev b) := by
    intro i
    induction i with
    | zero => intro a b; rfl
    | succ i ih =>
      intro a b
      rw [swaps, ih,hm,hm,swaps]
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have hr : Prod.map ev ev (round (· ++ ·) d k x y) = round m d k (ev x) (ev y) := by
      unfold round
      rw [hs,hp,hp,hm,hm,hm,hm]
    have p := congrArg Prod.fst hr
    have q := congrArg Prod.snd hr
    change ev (round (· ++ ·) d k x y).1 = _ at p
    change ev (round (· ++ ·) d k x y).2 = _ at q
    rw [law,ih,p,q,law]

theorem wordEquality {d k : Nat} (F : Model m d k) (hd : 0 < d)
    (ev : List Bool → M) (hm : ∀ x y : List Bool, ev (x++y) = m (ev x) (ev y))
    (hx : F.eligible (ev [false])) (hy : F.eligible (ev [true])) :
    ev (law (· ++ ·) d k d [false] [true]).1 =
    ev (law (· ++ ·) d k d [false] [true]).2 := by
  have h := evalLaw ev hm d k d [false] [true]
  exact (congrArg Prod.fst h).trans ((uniform F hd _ _ hx hy).trans (congrArg Prod.snd h).symm)
end WG.Law


namespace WG.Statement
universe u
variable {M : Type u} {s : Nat} {m : M → M → M}
def ev (m : M → M → M) (e : M) (P : Bool → M) : List Bool → M
  | [] => e
  | a::t => m (P a) (ev m e P t)

theorem evHom (e : M) (left : ∀ a, m e a = a) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (P : Bool → M) (a b : List Bool) : ev m e P (a++b) = m (ev m e P a) (ev m e P b) := by
  induction a with
  | nil => exact (left _).symm
  | cons i a ih => rw [List.cons_append,ev,ev,ih,assoc]

theorem evValue (e : M) (right : ∀ a, m a e = a) (P : Bool → M) (a : List Bool)
    (ha : a ≠ []) : value m P a = some (ev m e P a) := by
  induction a with
  | nil => contradiction
  | cons i a ih =>
    by_cases h : a = []
    · subst a; simp [value,ev,right]
    · rw [value,ih h,ev]

theorem identityOfCharts {A : Fin s → M} {d k : Nat} (F : WG.Law.Model m d k)
    (e : M) (left : ∀ a, m e a = a) (right : ∀ a, m a e = a)
    (hd : 0 < d) (eligible : ∀ x, member m A x → F.eligible x) : Identity m A := by
  have apart := WG.Law.syntaxDistinct d k
  let pair := WG.Law.law (· ++ ·) d k d [false] [true]
  have ha : pair.1 ≠ [] := apart.2.2.1
  have hb : pair.2 ≠ [] := apart.2.2.2
  refine ⟨pair.1,pair.2,ha,hb,apart.2.1,?_⟩
  intro P hp
  rw [evValue e right P _ ha,evValue e right P _ hb]
  apply congrArg some
  exact WG.Law.wordEquality F hd _ (evHom e left F.assoc P)
    (by simp only [ev,right];exact eligible _ (hp false))
    (by simp only [ev,right];exact eligible _ (hp true))

-- Each segment has a choice of values and each path has a bounded number
-- of crossings. No finiteness of the ambient set of vertices is imposed.
structure Segments (m : M → M → M) (A : Fin s → M) where
  e : M
  left : ∀ a, m e a = a
  q : Nat
  V : Type u
  W : Type u
  K : Type u
  pieces : Nat → List M
  tails : Nat → List M
  bound : Nat → Nat
  pieceLimit : ∀ n, (pieces n).length + 1 ≤ bound n
  tailLimit : ∀ n, (tails n).length ≤ bound n
  tiny : ∀ h c : Nat, 0 < h → ∃ N, ∀ n : Nat, N ≤ n → (bound (h*n))^c < 2^n
  split : ∀ n w z, w ≠ [] → List.length w ≤ n → value m A w = some z →
    ∃ (b : Nat) (p : WG.Rank.Crossings V b),
    Nonempty (WG.Rank.MinorModel V W K p.edge q) ∧
    ∃ t ∈ tails n, ∃ u : List M, (∀ x ∈ u, x ∈ pieces n) ∧
      u.length = b+1 ∧ WG.Rank.combine m t u = z

theorem slowOfSegments {A : Fin s → M} (S : Segments m A) : Subexponential m A := by
  intro h hh
  obtain ⟨N,hN⟩ := S.tiny h (2*S.q+1+1) hh
  refine ⟨N,?_⟩
  intro n hn
  let l := WG.Rank.slots m (S.e::S.pieces (h*n)) (S.tails (h*n)) (2*S.q+1)
  apply small_cover m A h n (l.map some)
  · unfold l
    rw [List.length_map,WG.Rank.slots_size,List.length_cons]
    have b := hN n hn
    rw [Nat.pow_succ] at b
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul
      (Nat.pow_le_pow_left (S.pieceLimit _) _) (S.tailLimit _)) b
  · intro w hw len
    cases e : value m A w with
    | none =>
      cases w with
      | nil => contradiction
      | cons i t => rw [value] at e; split at e <;> contradiction
    | some z =>
      obtain ⟨b,p,⟨F⟩,t,ht,u,hu,hlen,eq⟩ := S.split _ w z hw len e
      have hz := (WG.Rank.rankStep p F m S.e S.left _ _ t ht u hu hlen).1
      exact List.mem_map.mpr ⟨_,hz,congrArg some eq⟩

-- This reduction makes both mathematical inputs explicit.
-- It is deliberately not named TheoremB.
theorem reduceB {K : Type u} (F : FieldData K) {d s : Nat} (A : Fin s → Mat K d)
    (hd : 0 < d)
    (geometry : NoFreePair (mm F) A → Nonempty (Segments (mm F) A))
    (algebra : NoFreePair (mm F) A → ∃ (k : Nat) (C : WG.Law.Model (mm F) d k)
      (e : Mat K d), (∀ x, mm F e x = x) ∧ (∀ x, mm F x e = x) ∧
      (∀ x, member (mm F) A x → C.eligible x)) :
    (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
    (NoFreePair (mm F) A ↔ Identity (mm F) A) := by
  refine ⟨⟨matrix_slow_noFree F,?_⟩,⟨?_,identity_noFree⟩⟩
  · intro nf
    obtain ⟨S⟩ := geometry nf
    exact slowOfSegments S
  · intro nf
    obtain ⟨k,C,e,l,r,hs⟩ := algebra nf
    exact identityOfCharts C e l r hd hs
end WG.Statement

namespace WG.Statement
universe u
variable {M : Type u} {s : Nat} {m : M → M → M} {A : Fin s → M}

theorem member_mul (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    {x y : M} (hx : member m A x) (hy : member m A y) : member m A (m x y) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  exact ⟨a++b,by simp [ha],appendValue assoc A a b x y ea eb⟩

abbrev Carrier (m : M → M → M) (A : Fin s → M) := {x : M // member m A x}

def restrictMul (A : Fin s → M) (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (x y : Carrier m A) : Carrier m A :=
  ⟨m x.val y.val,member_mul assoc x.property y.property⟩

def gens (m : M → M → M) (A : Fin s → M) (i : Fin s) : Carrier m A :=
  ⟨A i,⟨[i],by simp,rfl⟩⟩

theorem valueMap {X : Type} {V : Type u} (f : V → M) {p : V → V → V}
    (map : ∀ a b, f (p a b) = m (f a) (f b)) (P : X → V) (w : List X) :
    Option.map f (value p P w) = value m (fun i => f (P i)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [value,value,← ih]
    cases value p P w <;> simp [map]

theorem sub_to_main (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (h : Subexponential (restrictMul A assoc) (gens m A))
    (law : Identity (restrictMul A assoc) (gens m A)) :
    (Subexponential m A ↔ NoFreePair m A) ∧ (NoFreePair m A ↔ Identity m A) := by
  let p := restrictMul A assoc
  let B := gens m A
  let f : Carrier m A → M := Subtype.val
  have hp : ∀ a b, f (p a b) = m (f a) (f b) := fun _ _ => rfl
  have compat : ∀ w, Option.map f (value p B w) = value m A w :=
    valueMap f hp B
  have slow : Subexponential m A := by
    intro k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨N,?_⟩
    intro n hn
    rintro ⟨g,hg,inj⟩
    apply hN n hn
    refine ⟨g,hg,?_⟩
    intro a b ha hb e
    apply inj a b ha hb
    rw [← compat,← compat,e]
  have id : Identity m A := by
    obtain ⟨a,b,ha,hb,ne,eq⟩ := law
    refine ⟨a,b,ha,hb,ne,?_⟩
    intro P hP
    let Q : Bool → Carrier m A := fun i => ⟨P i,hP i⟩
    have hQ : ∀ i, member p B (Q i) := by
      intro i
      obtain ⟨w,hw,ew⟩ := hP i
      refine ⟨w,hw,?_⟩
      have hw' := (compat w).trans ew
      cases e : value p B w with
      | none => rw [e] at hw'; contradiction
      | some z =>
        rw [e] at hw'
        exact congrArg some (Subtype.ext (Option.some.inj hw'))
    have hh := congrArg (Option.map f) (eq Q hQ)
    rw [valueMap f hp,valueMap f hp] at hh
    exact hh
  exact ⟨⟨sub_noFree assoc,fun _ => slow⟩,⟨fun _ => id,identity_noFree⟩⟩

theorem finiteProductsB (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (l : List M) (cover : ∀ x, member m A x → x ∈ l) :
    (Subexponential m A ↔ NoFreePair m A) ∧ (NoFreePair m A ↔ Identity m A) := by
  classical
  have lift : ∀ t : List M, ∃ L : List (Carrier m A), ∀ x : Carrier m A, x.val ∈ t → x ∈ L := by
    intro t
    induction t with
    | nil => exact ⟨[],by simp⟩
    | cons a t ih =>
      obtain ⟨L,hL⟩ := ih
      by_cases ha : member m A a
      · refine ⟨⟨a,ha⟩::L,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · exact List.mem_cons.mpr (.inl (Subtype.ext e))
        · exact List.mem_cons.mpr (.inr (hL x e))
      · refine ⟨L,?_⟩
        intro x hx
        apply hL
        rcases List.mem_cons.mp hx with e|e
        · exact False.elim (ha (e ▸ x.property))
        · exact e
  obtain ⟨L,hL⟩ := lift l
  have fin : Listed (Carrier m A) := ⟨L,fun x => hL x (cover x.val x.property)⟩
  exact sub_to_main assoc (listedSlow _ _ fin) (listedIdentity _ _ fin)

theorem centralWord (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (x : M) (hx : ∀ i, m x (A i) = m (A i) x) (y : M) (hy : member m A y) :
    m x y = m y x := by
  obtain ⟨w,_,ew⟩ := hy
  induction w generalizing y with
  | nil => contradiction
  | cons a t ih =>
    rw [value] at ew
    cases h : value m A t with
    | none => rw [h] at ew; cases ew; exact hx a
    | some z =>
      rw [h] at ew
      cases ew
      rw [← assoc,hx,assoc,ih z (by intro e;subst t;contradiction) h,assoc]

theorem commutingGeneratorsB (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (comm : ∀ i j, m (A i) (A j) = m (A j) (A i)) :
    (Subexponential m A ↔ NoFreePair m A) ∧ (NoFreePair m A ↔ Identity m A) := by
  have ax : ∀ x y z, restrictMul A assoc (restrictMul A assoc x y) z =
      restrictMul A assoc x (restrictMul A assoc y z) :=
    fun x y z => Subtype.ext (assoc x.val y.val z.val)
  have co : ∀ x y, restrictMul A assoc x y = restrictMul A assoc y x := by
    intro x y
    apply Subtype.ext
    exact centralWord assoc x.val
      (fun i => (centralWord assoc (A i) (comm i) _ x.property).symm) _ y.property
  have b := commB _ ax co (gens m A)
  have h := commSlow _ ax co (gens m A)
  exact sub_to_main assoc h (b.2.mp (b.1.mp h))
end WG.Statement













namespace WG.Rank
open WG.Statement
universe u
variable {K : Type u} (F : FieldData K)
abbrev Vec (K : Type u) (q : Nat) := Fin q → K
def origin (q : Nat) : Vec K q := fun _ => F.zero
def plusV {q : Nat} (x y : Vec K q) : Vec K q := fun i => F.add (x i) (y i)
def timesV {q : Nat} (a : K) (x : Vec K q) : Vec K q := fun i => F.mul a (x i)

theorem pivot (P : Nat → Prop) (n : Nat) :
    ∃ r, r ≤ n ∧ (∀ i, i < r → ¬ P i) ∧ (r < n → P r) := by
  induction n with
  | zero => exact ⟨0,by omega,by intros;omega,by intro;omega⟩
  | succ n ih =>
    obtain ⟨r,hr,h,hp⟩ := ih
    by_cases e : r < n
    · exact ⟨r,by omega,h,fun _ => hp e⟩
    have eq : r = n := by omega
    subst r
    by_cases a : P n
    · exact ⟨n,by omega,h,fun _ => a⟩
    · refine ⟨n+1,by omega,?_,by intro;omega⟩
      intro i hi
      by_cases b : i = n
      · exact b.symm ▸ a
      · exact h i (by omega)

-- Embed a span in one more dimension by putting a zero in front.
noncomputable def pad {q : Nat} (v : Vec K q) : Vec K (q+1) := Fin.cases F.zero v

theorem embedSpan {q : Nat} {v : Nat → Vec K (q+1)} {w : Nat → Vec K q} {n j : Nat}
    (inside : ∀ i, i < j → Span (origin F _) (plusV F) (timesV F) v n (pad F (w i)))
    {x : Vec K q} (hx : Span (origin F _) (plusV F) (timesV F) w j x) :
    Span (origin F _) (plusV F) (timesV F) v n (pad F x) := by
  induction hx with
  | base =>
    have eq : pad F (origin F q) = origin F (q+1) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [eq]; exact .base
  | gen i h => exact inside i h
  | @plus a b _ _ ha hb =>
    have eq : pad F (plusV F a b) = plusV F (pad F a) (pad F b) := by
      funext i; cases i using Fin.cases
      · exact (F.addZero _).symm
      · rfl
    rw [eq]; exact .plus ha hb
  | @scale k a _ ha =>
    have eq : pad F (timesV F k a) = timesV F k (pad F a) := by
      funext i; cases i using Fin.cases
      · exact (zeroMul F k).symm
      · rfl
    rw [eq]; exact .scale k ha

theorem cancelV {q : Nat} (a : K) (x y : Vec K q) :
    plusV F (plusV F x (timesV F a y)) (timesV F (F.neg a) y) = x := by
  funext i
  change F.add (F.add (x i) (F.mul a (y i))) (F.mul (F.neg a) (y i)) = x i
  rw [F.addAssoc,F.mulComm a,F.mulComm (F.neg a),← F.distrib,F.addNeg,zeroMul,F.addZero]

-- Delete the first column with nonzero leading coordinate, if it exists.
-- Earlier columns need no pivot, so the resulting dependence is triangular.
theorem vectorDim (q : Nat) (v : Nat → Vec K q) :
    ∃ j, j ≤ q ∧ Span (origin F q) (plusV F) (timesV F) v j (v j) := by
  induction q with
  | zero =>
    have e : v 0 = origin F 0 := funext (fun i => Fin.elim0 i)
    refine ⟨0,by omega,?_⟩
    rw [e]; exact .base
  | succ q ih =>
    obtain ⟨r,hr,before,atR⟩ := pivot (fun i => v i 0 ≠ F.zero) (q+1)
    let skip := fun i : Nat => if i < r then i else i+1
    let coeff := fun i => F.mul (F.neg (v (skip i) 0)) (F.inv (v r 0))
    let u := fun i => if i < r then v (skip i)
      else plusV F (v (skip i)) (timesV F (coeff i) (v r))
    let w := fun i (k : Fin q) => u i k.succ
    have lift : ∀ i, i ≤ q → pad F (w i) = u i := by
      intro i hi
      funext k
      cases k using Fin.cases with
      | zero =>
        change F.zero = u i 0
        by_cases b : i < r
        · have e : v i 0 = F.zero := Classical.byContradiction (before i b)
          simp only [u,skip,ite_eq_left b,e]
        · have e := atR (by omega)
          have mulInv : F.mul (F.inv (v r 0)) (v r 0) = F.one :=
            (F.mulComm _ _).trans (F.mulInv _ e)
          simp only [u,ite_eq_right b,plusV,timesV,coeff,F.mulAssoc,mulInv,F.mulOne,F.addNeg]
      | succ => rfl
    obtain ⟨j,hj,dep⟩ := ih w
    have bound : skip j ≤ q+1 := by unfold skip;split <;> omega
    refine ⟨skip j,bound,?_⟩
    have inside : ∀ i, i < j → Span (origin F _) (plusV F) (timesV F) v (skip j) (pad F (w i)) := by
      intro i hi
      rw [lift i (by omega)]
      have lt : skip i < skip j := by unfold skip;split <;> split <;> omega
      unfold u
      split
      · exact .gen _ lt
      · have lt' : r < skip j := by unfold skip;split <;> omega
        exact .plus (.gen _ lt) (.scale _ (.gen _ lt'))
    have h := embedSpan F inside dep
    rw [lift j hj] at h
    unfold u at h
    split at h
    · exact h
    · have lt : r < skip j := by unfold skip;split <;> omega
      have res := Span.plus h (.scale (F.neg (coeff j)) (.gen r lt))
      rw [cancelV] at res
      exact res

noncomputable def dot {q : Nat} (x y : Vec K q) := finiteSum F q (fun i => F.mul (x i) (y i))

def dotModel {V : Type u} {q : Nat} {edge : V → V → Prop} (row col : V → Vec K q)
    (crit : ∀ a b, dot F (row a) (col b) = F.zero ↔ ¬ edge a b) :
    MinorModel V (Vec K q) K edge q where
  zero := origin F q
  add := plusV F
  smul := timesV F
  col := col
  null := fun a x => dot F (row a) x = F.zero
  criterion := crit
  base := by
    intro a
    simp only [dot,origin,zeroMul,sumZero]
  plus := by
    intro a x y h k
    unfold dot at *
    simp only [plusV,F.distrib,sumAdd,h,k,F.addZero]
  scale := by
    intro a k x h
    have e : dot F (row a) (timesV F k x) = F.mul k (dot F (row a) x) := by
      unfold dot
      rw [sumMul]
      apply congrArg (finiteSum F q)
      funext i
      unfold timesV
      rw [← F.mulAssoc,F.mulComm _ k,F.mulAssoc]
    rw [e,h,zeroMul]
  dim := vectorDim F q

theorem dotCrossings {V : Type u} {q n : Nat} (p : Crossings V n) (row col : V → Vec K q)
    (crit : ∀ a b, dot F (row a) (col b) = F.zero ↔ ¬ p.edge a b) : n ≤ 2*q :=
  crossings_le p (dotModel F row col crit)
end WG.Rank


namespace WG.Rank
open WG.Statement
universe u
variable {K V : Type u}

-- In a finite selection of cyclic components, the base vertices are
-- ordered so that there is no edge pointing back to any earlier base.
theorem cyclic_le (F : FieldData K) {n q : Nat} (base : Nat → V)
    (row col : V → Vec K q)
    (loops : ∀ i, i < n → dot F (row (base i)) (col (base i)) ≠ F.zero)
    (ordered : ∀ i j, i < j → j < n → dot F (row (base j)) (col (base i)) = F.zero) :
    n ≤ q := by
  by_cases big : q < n
  · let edge := fun a b => dot F (row a) (col b) ≠ F.zero
    have crit : ∀ a b, dot F (row a) (col b) = F.zero ↔ ¬ edge a b := by
      intro a b
      exact ⟨fun h e => e h,fun h => Classical.byContradiction h⟩
    let D := dotModel F row col crit
    let v := fun j => col (base j)
    obtain ⟨j,hj,dep⟩ := D.dim v
    have jn : j < n := by omega
    have aux : ∀ z, Span D.zero D.add D.smul v j z → D.null (base j) z := by
      intro z hz
      induction hz with
      | base => exact D.base _
      | gen i hi => exact ordered i j hi jn
      | plus _ _ ha hb => exact D.plus _ _ _ ha hb
      | scale k _ h => exact D.scale _ k _ h
    exact False.elim (loops j jn (aux _ dep))
  · omega
end WG.Rank




/- Axiom dependencies. -/












































































/- The identity criterion is a separate assertion. -/
namespace WG.Statement
universe u
def Criterion : Prop :=
  ∀ (K : Type u) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
    ∀ A : Fin s → Mat K d, NoFreePair (mm F) A ↔ Identity (mm F) A

theorem splitB : TheoremB.{u} ↔ GrowthAlternative.{u} ∧ Criterion.{u} := by
  constructor
  · intro b
    exact ⟨fun K F d s hd hs A => (b K F d s hd hs A).1,
           fun K F d s hd hs A => (b K F d s hd hs A).2⟩
  · rintro ⟨g,c⟩ K F d s hd hs A
    exact ⟨g K F d s hd hs A,c K F d s hd hs A⟩

def GrowthDirection : Prop :=
  ∀ (K : Type u) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
    ∀ A : Fin s → Mat K d, NoFreePair (mm F) A → Subexponential (mm F) A

theorem original_iff_remaining : GrowthAlternative.{u} ↔ GrowthDirection.{u} := by
  constructor
  · intro h K F d s hd hs A
    exact (h K F d s hd hs A).mpr
  · intro h K F d s hd hs A
    exact ⟨matrix_slow_noFree F,h K F d s hd hs A⟩
end WG.Statement




namespace WG.Statement
universe u
variable {K : Type u} (F : FieldData K)

def unitMat (d : Nat) : Mat K d :=
  fun i j => if i = j then F.one else F.zero

-- A finite sum supported on a single index equals its value there.
theorem finiteSum_single {n : Nat} (f : Fin n → K) (i : Fin n)
    (off : ∀ j, j ≠ i → f j = F.zero) : finiteSum F n f = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => f j.succ) = (fun _ => F.zero) :=
        funext (fun j => off j.succ (Fin.succ_ne_zero j))
      rw [finiteSum, h, sumZero, F.addZero]
    | succ i =>
      have h := ih (fun j : Fin n => f j.succ) i (fun j hj => off j.succ (fun e => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val e)))))
      rw [finiteSum, off 0 (Ne.symm (Fin.succ_ne_zero i)), h, F.addComm, F.addZero]

theorem mm_left {d : Nat} (x : Mat K d) : mm F (unitMat F d) x = x := by
  funext i j
  unfold mm
  rw [finiteSum_single F _ i]
  · rw [unitMat, ite_eq_left rfl, F.mulComm, F.mulOne]
  · intro k hk
    simp only [unitMat, ite_eq_right (Ne.symm hk)]
    rw [F.mulComm, zeroMul]

theorem mm_right {d : Nat} (x : Mat K d) : mm F x (unitMat F d) = x := by
  funext i j
  unfold mm
  rw [finiteSum_single F _ j]
  · rw [unitMat, ite_eq_left rfl, F.mulOne]
  · intro k hk
    simp only [unitMat, ite_eq_right hk, zeroMul]

end WG.Statement









/- Turn a genuine local subgroup with a simple commutator law into a
   Chart. Its identity need not be the ambient identity and its inverses
   need not be in the input semigroup. No matrix structure is postulated. -/
namespace WG.Law
open WG.Statement
universe v
variable {M : Type v} {m : M → M → M} {d k r s : Nat}

-- Associativity is inherited from the ambient multiplication.
structure LocalGroup (m : M → M → M) where
  carrier : M → Prop
  unit : M
  inv : M → M
  one_mem : carrier unit
  mul_mem : ∀ {x y}, carrier x → carrier y → carrier (m x y)
  inv_mem : ∀ {x}, carrier x → carrier (inv x)
  left : ∀ {x}, carrier x → m unit x = x
  right : ∀ {x}, carrier x → m x unit = x
  leftInv : ∀ {x}, carrier x → m (inv x) x = unit
  rightInv : ∀ {x}, carrier x → m x (inv x) = unit

namespace LocalGroup
variable (G : LocalGroup m)

-- [x,y] = (yx)^(-1) (xy) = x^(-1) y^(-1) x y in the local group.
def comm (x y : M) : M := m (G.inv (m y x)) (m x y)

theorem comm_mem {x y : M} (hx : G.carrier x) (hy : G.carrier y) :
    G.carrier (G.comm x y) :=
  G.mul_mem (G.inv_mem (G.mul_mem hy hx)) (G.mul_mem hx hy)

theorem slide (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    {x y : M} (hx : G.carrier x) (hy : G.carrier y) :
    m x y = m (m y x) (G.comm x y) := by
  unfold comm
  rw [← assoc, G.rightInv (G.mul_mem hy hx), G.left (G.mul_mem hx hy)]

-- A value of weight i+1 is a single left-normed commutator, not
-- an arbitrary member of the subgroup generated by those commutators.
inductive Simple (G : LocalGroup m) : Nat → M → Prop
  | atom {x} : G.carrier x → Simple G 0 x
  | step {i x y} : Simple G i x → G.carrier y → Simple G (i+1) (G.comm x y)

theorem simple_mem {i x} (hx : G.Simple i x) : G.carrier x := by
  induction hx with
  | atom h => exact h
  | step _ h ih => exact G.comm_mem ih h

def ClassAtMost (r : Nat) : Prop := ∀ x, G.Simple r x → x = G.unit

-- One may use a central filtration in place of a simple commutator law.
theorem ofFiltration (C : Nat → M → Prop)
    (start : ∀ x, G.carrier x → C 0 x)
    (step : ∀ i x y, C i x → G.carrier y → C (i+1) (G.comm x y))
    (stop : ∀ x, C r x → x = G.unit) : G.ClassAtMost r := by
  have incl : ∀ i x, G.Simple i x → C i x := by
    intro i x h
    induction h with
    | atom a => exact start _ a
    | step _ hy ih => exact step _ _ _ ih hy
  exact fun x hx => stop x (incl _ _ hx)

theorem class_mono (h : G.ClassAtMost r) (le : r ≤ d) : G.ClassAtMost d := by
  induction le with
  | refl => exact h
  | step _ ih =>
    intro z hz
    cases hz with
    | @step _ x y hx hy =>
      have e := ih x hx
      rw [e, comm, G.right hy, G.left hy, G.leftInv hy]

def toChart (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    {p q : M} (hp : G.carrier p) (hq : G.carrier q)
    (nilp : G.ClassAtMost d) : Chart m d p q where
  inside := G.carrier
  C := G.Simple
  first := hp
  second := hq
  closed := fun _ _ a b => G.mul_mem a b
  start := by
    refine ⟨m (G.inv p) q, .atom (G.mul_mem (G.inv_mem hp) hq), ?_⟩
    rw [← assoc, G.rightInv hp, G.left hq]
  move := fun _ h a hh ha =>
    ⟨G.comm h a, .step hh ha, G.slide assoc (G.simple_mem hh) ha⟩
  last := by
    intro h a hh ha
    rw [nilp h hh, G.right ha]

theorem swaps_eq (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    {p q : M} (hp : G.carrier p) (hq : G.carrier q)
    (nilp : G.ClassAtMost r) (le : r ≤ d) :
    (swaps m d p q).1 = (swaps m d p q).2 :=
  advance assoc (G.toChart assoc hp hq (G.class_mono nilp le))

end LocalGroup

structure RankData (m : M → M → M) (d : Nat) where
  rank : M → Nat
  bound : ∀ x, rank x ≤ d
  zero : ∀ x y, rank x = 0 → rank y = 0 → x = y
  leL : ∀ a b, rank (m a b) ≤ rank a
  leR : ∀ a b, rank (m a b) ≤ rank b

-- k means exponent k+1. Only the two powered elements must be in G.
-- We neither put all of S in G nor require G to be contained in S.
def PowerGroups (R : RankData m d) (A : Fin s → M) (k : Nat) : Prop :=
  ∀ x y, member m A x → member m A y → 0 < R.rank x →
    R.rank (m (m x x) x) = R.rank x → R.rank (m (m x y) x) = R.rank x →
    ∃ G : LocalGroup m,
      G.carrier (pow m (m (m x x) x) k) ∧
      G.carrier (pow m (m (m x y) x) k) ∧ G.ClassAtMost (R.rank x)

variable {A : Fin s → M} {R : RankData m d}

noncomputable def powerModel (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (ready : PowerGroups R A k) : Model m d k where
  rank := R.rank
  bound := R.bound
  zero := R.zero
  leL := R.leL
  leR := R.leR
  assoc := assoc
  eligible := member m A
  mem_mul := fun _ _ a b => member_mul assoc a b
  stable := by
    intro x y hx hy pos cube sand
    have g := ready x y hx hy pos cube sand
    have hs := Classical.choose_spec g
    exact (Classical.choose g).toChart assoc hs.1 hs.2.1
      ((Classical.choose g).class_mono hs.2.2 (R.bound x))

theorem lawOfPowerGroups (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (hd : 0 < d) (ready : PowerGroups R A k)
    (x y : M) (hx : member m A x) (hy : member m A y) :
    (law m d k d x y).1 = (law m d k d x y).2 :=
  uniform (powerModel assoc ready) hd x y hx hy

theorem identityOfPowerGroups (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (e : M) (left : ∀ a, m e a = a) (right : ∀ a, m a e = a)
    (hd : 0 < d) (ready : PowerGroups R A k) : Identity m A :=
  identityOfCharts (powerModel assoc ready) e left right hd (fun _ h => h)

end WG.Law











/- Descending-rank counting. All definitions in this section are
   independent of the Segments construction. -/
namespace WG.Descent
open WG.Statement
universe u

-- Use all radii R <= h*n. This removes the need for monotone catalogues.
def Tiny (a : Nat → Nat) : Prop :=
  ∀ h : Nat, 0 < h → ∃ N, ∀ n : Nat, N ≤ n → ∀ R, R ≤ h*n → a R < 2^n

theorem tinyConst (c : Nat) : Tiny (fun _ => c) := by
  intro h _
  obtain ⟨N,b⟩ := powDominates 1 1
  refine ⟨N+c,?_⟩
  intro n hn _ _
  have e := b n (by omega)
  rw [Nat.pow_one,Nat.one_mul] at e
  exact Nat.lt_of_le_of_lt (by omega : c ≤ n+1) e

theorem tinyPair {a b : Nat → Nat} (x : Tiny a) (y : Tiny b) :
    Tiny (fun R => a R + b R) ∧ Tiny (fun R => a R * b R) := by
  have both : ∀ h : Nat, 0 < h → ∃ N, ∀ n : Nat, N ≤ n → ∀ R, R ≤ h*n →
      a R + b R < 2^n ∧ a R * b R < 2^n := by
    intro h hh
    obtain ⟨i,hi⟩ := x (h*3) (by omega)
    obtain ⟨j,hj⟩ := y (h*3) (by omega)
    refine ⟨3*(i+j+2),?_⟩
    intro n hn R hr
    let t := n / 3 + 1
    have ht : R ≤ h*3*t := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans hr (Nat.mul_le_mul_left h (by unfold t;omega))
    have ha := hi t (by unfold t;omega) R ht
    have hb := hj t (by unfold t;omega) R ht
    constructor
    · have pow : (2:Nat)^(t+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold t;omega)
      rw [Nat.pow_succ] at pow
      omega
    · have pow : (2:Nat)^(t+t) ≤ 2^n := Nat.pow_le_pow_right (by decide) (by unfold t;omega)
      rw [Nat.pow_add] at pow
      have le := Nat.mul_le_mul ha hb
      rw [Nat.succ_mul,Nat.mul_succ] at le
      omega
  constructor
  · intro h hh
    obtain ⟨N,e⟩ := both h hh
    exact ⟨N,fun n hn R hr => (e n hn R hr).1⟩
  · intro h hh
    obtain ⟨N,e⟩ := both h hh
    exact ⟨N,fun n hn R hr => (e n hn R hr).2⟩

theorem tinyScale {a : Nat → Nat} (x : Tiny a) : Tiny (fun R => a (2*R)) := by
  intro h hh
  obtain ⟨N,e⟩ := x (2*h) (by omega)
  refine ⟨N,?_⟩
  intro n hn R hr
  exact e n hn _ (by rw [Nat.mul_assoc];omega)

variable {M G Y : Type u}

def Light (C : Nat → List M) := Tiny (fun n => (C n).length)

theorem lightCons {C : Nat → List M} (h : Light C) (x : M) :
    Light (fun n => x :: C n) := by
  unfold Light
  simp only [List.length_cons]
  exact (tinyPair h (tinyConst 1)).1

theorem lightAppend {C D : Nat → List M} (h : Light C) (k : Light D) :
    Light (fun n => C n ++ D n) := by
  unfold Light
  simp only [List.length_append]
  exact (tinyPair h k).1

def pairs (f : M → G → Y) (xs : List M) (ys : List G) :=
  xs.flatMap fun x => ys.map (f x)

theorem pairMem (f : M → G → Y) {xs : List M} {ys : List G} {x : M} {y : G}
    (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ pairs f xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem pairSize (f : M → G → Y) (xs : List M) (ys : List G) :
    (pairs f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons a t ih =>
    unfold pairs at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem lightPairs {C : Nat → List M} {D : Nat → List G} (f : M → G → Y)
    (h : Light C) (k : Light D) : Light (fun n => pairs f (C n) (D n)) := by
  unfold Light
  simp only [pairSize]
  exact (tinyPair h k).2

theorem lightSlots (m : M → M → M) {C D : Nat → List M} (x : Light C)
    (y : Light D) (k : Nat) :
    Light (fun n => WG.Rank.slots m (C n) (D n) k) := by
  induction k with
  | zero => exact y
  | succ k ih => exact lightPairs m x ih

-- A transfer property of the coordinate monoid, independent of ranks,
-- matrices and the particular set of generators. A letter may be used at
-- each of several costs. Counting distinct values up to cost n loses at
-- most a factor n relative to counting (cost,value) pairs.
inductive Paid (mul : G → G → G) (one : G) (L : Nat → G → Prop) : Nat → G → Prop
  | empty : Paid mul one L 0 one
  | cons {k l x y} : L k x → Paid mul one L l y → Paid mul one L (k+l) (mul x y)

def Covered (P : Nat → G → Prop) :=
  ∃ C : Nat → List G, Light C ∧ ∀ k x, P k x → ∀ n, k ≤ n → x ∈ C n

def Weighted (mul : G → G → G) (one : G) :=
  ∀ L : Nat → G → Prop, (∀ k x, L k x → 0 < k) → Covered L → Covered (Paid mul one L)

variable {s : Nat} {m : M → M → M} {A : Fin s → M}

def High (m : M → M → M) (A : Fin s → M) (rk : M → Nat) (r : Nat)
    (n : Nat) (x : M) :=
  r < rk x ∧ ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some x

def Tail (m : M → M → M) (A : Fin s → M) (rk : M → Nat) (r : Nat)
    (e : M) (k : Nat) (x : M) := x = e ∨ High m A rk r k x

-- A complete block of length k is one last generator after a higher-rank
-- prefix or an empty prefix. Overcounting is allowed.
def Block (m : M → M → M) (A : Fin s → M) (rk : M → Nat) (r : Nat)
    (e : M) (k : Nat) (x : M) :=
  0 < k ∧ ∃ y i, Tail m A rk r e k y ∧ m y (A i) = x

def EdgeCost (B : Nat → M → Prop) (f : M → M → G) (k : Nat) (g : G) :=
  ∃ i j x y, B i x ∧ B j y ∧ i+j = k ∧ f x y = g

theorem coveredTail {rk : M → Nat} {r : Nat} (e : M) (h : Covered (High m A rk r)) :
    Covered (Tail m A rk r e) := by
  obtain ⟨C,hC,mem⟩ := h
  refine ⟨_,lightCons hC e,?_⟩
  intro k x hx n le
  exact List.mem_cons.mpr (Or.imp_right (fun h => mem _ _ h n le) hx)

theorem coveredBlock {rk : M → Nat} {r : Nat} (e : M) (h : Covered (High m A rk r)) :
    Covered (Block m A rk r e) := by
  obtain ⟨T,hT,mem⟩ := coveredTail e h
  let g := List.ofFn A
  have small : Light (fun _ => g) := tinyConst g.length
  refine ⟨_,lightPairs m hT small,?_⟩
  rintro k x ⟨_,y,i,hy,rfl⟩ n le
  exact pairMem m (mem k y hy n le) (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem coveredEdge {B : Nat → M → Prop} (h : Covered B) (f : M → M → G) :
    Covered (EdgeCost B f) := by
  obtain ⟨C,hC,mem⟩ := h
  refine ⟨_,lightPairs f hC hC,?_⟩
  rintro k g ⟨i,j,x,y,hx,hy,eq,rfl⟩ n le
  exact pairMem f (mem i x hx n (by omega)) (mem j y hy n (by omega))

-- Walk B ... t i x y g records a nonempty internal segment of total
-- length t, first length i, endpoints x,y, and coordinate product g.
inductive Walk (B : Nat → M → Prop) (f : M → M → G) (mul : G → G → G) (one : G) :
    Nat → Nat → M → M → G → Prop
  | single {i x} : B i x → Walk B f mul one i i x x one
  | step {i j t x y z g} : B i x → Walk B f mul one t j y z g →
      Walk B f mul one (i+t) i x z (mul (f x y) g)

-- The first block has only been charged once. Reserving its length is
-- what makes the induction work for arbitrarily many edges.
theorem charge {B : Nat → M → Prop} {f : M → M → G} {mul : G → G → G}
    {one : G} {t i : Nat} {x y : M} {g : G} (w : Walk B f mul one t i x y g) :
    B i x ∧ i ≤ t ∧ (∃ j, j ≤ t ∧ B j y) ∧
    ∃ k, k+i ≤ 2*t ∧ Paid mul one (EdgeCost B f) k g := by
  induction w with
  | @single i x hi =>
    exact ⟨hi,by omega,⟨i,by omega,hi⟩,0,by omega,.empty⟩
  | @step i j t x y z g hi _ ih =>
    obtain ⟨hj,le,⟨l,hl,hz⟩,k,hk,hg⟩ := ih
    exact ⟨hi,by omega,⟨l,by omega,hz⟩,i+j+k,by omega,
      .cons ⟨i,j,x,y,hi,hj,rfl,rfl⟩ hg⟩

def Segment (B : Nat → M → Prop) (f : M → M → G) (mul : G → G → G)
    (one : G) (decode : M → G → M → M) (n : Nat) (v : M) :=
  ∃ t i x y g, t ≤ n ∧ Walk B f mul one t i x y g ∧ decode x g y = v

theorem coveredSegment {B : Nat → M → Prop} (hb : Covered B)
    (pos : ∀ k x, B k x → 0 < k) (f : M → M → G) {mul : G → G → G}
    {one : G} (wt : Weighted mul one) (decode : M → G → M → M) :
    Covered (Segment B f mul one decode) := by
  have positive : ∀ k g, EdgeCost B f k g → 0 < k := by
    rintro k g ⟨i,j,x,y,hx,_,e,_⟩
    have := pos i x hx
    omega
  obtain ⟨C,hC,c⟩ := wt _ positive (coveredEdge hb f)
  obtain ⟨D,hD,d⟩ := hb
  have twice : Light (fun n => C (2*n)) := tinyScale hC
  let out := fun x (a : G × M) => decode x a.1 a.2
  refine ⟨_,lightPairs out hD (lightPairs Prod.mk twice hD),?_⟩
  rintro k v ⟨t,i,x,y,g,ht,w,rfl⟩ n le
  obtain ⟨hx,hi,⟨j,hj,hy⟩,l,hl,hg⟩ := charge w
  exact pairMem out (d i x hx n (by omega))
    (pairMem Prod.mk (c l g hg (2*n) (by omega)) (d j y hy n (by omega)))

-- Geometry for one fixed positive rank. The coordinate structure can be
-- a finite direct product, one factor for each cyclic component. It must
-- handle ALL weighted alphabets, not just the words being counted here.
variable {K : Type u} {d : Nat}
structure Layer (F : FieldData K) (m : M → M → M) (A : Fin s → M)
    (rk : M → Nat) (r : Nat) (e : M) where
  q : Nat
  V : Type u
  row : V → WG.Rank.Vec K q
  col : V → WG.Rank.Vec K q
  G : Type u
  mul : G → G → G
  one : G
  transfer : Weighted mul one
  coord : M → M → G
  decode : M → G → M → M
  split : ∀ n w z, w ≠ [] → List.length w ≤ n → value m A w = some z → rk z = r →
    ∃ (b : Nat) (p : WG.Rank.Crossings V b),
      (∀ a c, WG.Rank.dot F (row a) (col c) = F.zero ↔ ¬ p.edge a c) ∧
      ∃ t, Tail m A rk r e n t ∧
      ∃ u : List M, (∀ x ∈ u, Segment (Block m A rk r e) coord mul one decode n x) ∧
        u.length = b+1 ∧ WG.Rank.combine m t u = z

theorem descendOne {F : FieldData K} {rk : M → Nat} {r : Nat} {e : M}
    (left : ∀ x, m e x = x) (L : Layer F m A rk (r+1) e)
    (higher : Covered (High m A rk (r+1))) : Covered (High m A rk r) := by
  have hb := coveredBlock e higher
  obtain ⟨P,lightP,memP⟩ := coveredSegment hb (fun _ _ h => h.1) L.coord L.transfer L.decode
  obtain ⟨T,lightT,memT⟩ := coveredTail e higher
  have all := lightSlots m (lightCons lightP e) lightT (2*L.q+1)
  obtain ⟨H,lightH,memH⟩ := higher
  refine ⟨_,lightAppend lightH all,?_⟩
  rintro k z ⟨hz,w,hw,hk,ev⟩ n kn
  apply List.mem_append.mpr
  by_cases hi : r+1 < rk z
  · exact .inl (memH k z ⟨hi,w,hw,hk,ev⟩ n kn)
  right
  obtain ⟨b,p,crit,t,ht,u,hu,len,eq⟩ := L.split k w z hw hk ev (by omega)
  have bound := WG.Rank.dotCrossings F p L.row L.col crit
  rw [← eq]
  exact WG.Rank.covers m e left (P n) (T n) t (memT k t ht n kn) (2*L.q+1) u
    (fun x hx => memP k x (hu x hx) n kn) (by omega)

theorem aboveTop {rk : M → Nat} {r : Nat} (bound : ∀ x, rk x ≤ r) :
    Covered (High m A rk r) := by
  refine ⟨fun _ => [],tinyConst 0,?_⟩
  intro k x hx
  exact False.elim (Nat.not_lt_of_le (bound x) hx.1)

theorem descendAll {F : FieldData K} {rk : M → Nat} {e : M}
    (left : ∀ x, m e x = x) (bound : ∀ x, rk x ≤ d)
    (layers : ∀ r, 0 < r → r ≤ d → Nonempty (Layer F m A rk r e)) :
    Covered (High m A rk 0) := by
  have aux : ∀ k r, r+k = d → Covered (High m A rk r) := by
    intro k
    induction k with
    | zero =>
      intro r h
      have hr : r = d := by omega
      subst r
      exact aboveTop bound
    | succ k ih =>
      intro r h
      obtain ⟨L⟩ := layers (r+1) (by omega) (by omega)
      exact descendOne left L (ih (r+1) (by omega))
  exact aux d 0 (by omega)

theorem slowByRank {F : FieldData K} {rk : M → Nat} {e : M}
    (left : ∀ x, m e x = x) (bound : ∀ x, rk x ≤ d)
    (zero : ∀ x y, rk x = 0 → rk y = 0 → x = y)
    (layers : ∀ r, 0 < r → r ≤ d → Nonempty (Layer F m A rk r e)) :
    Subexponential m A := by
  obtain ⟨P,hP,mem⟩ := descendAll left bound layers
  have extra : ∃ a, ∀ x, rk x = 0 → x = a := by
    by_cases h : ∃ a, rk a = 0
    · obtain ⟨a,ha⟩ := h
      exact ⟨a, fun x hx => zero x a hx ha⟩
    · exact ⟨e,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  obtain ⟨a,ha⟩ := extra
  intro h hh
  obtain ⟨N,hN⟩ := lightCons hP a h hh
  refine ⟨N,?_⟩
  intro n hn
  apply small_cover m A h n ((a::P (h*n)).map some)
  · rw [List.length_map]
    exact hN n hn _ (Nat.le_refl _)
  · intro w hw len
    cases ev : value m A w with
    | none =>
      cases w with
      | nil => contradiction
      | cons i t => rw [value] at ev; split at ev <;> contradiction
    | some z =>
      apply List.mem_map.mpr
      refine ⟨z,List.mem_cons.mpr ?_,rfl⟩
      by_cases hz : rk z = 0
      · exact .inl (ha z hz)
      · exact .inr (mem _ z ⟨by omega,w,hw,len,ev⟩ _ (Nat.le_refl _))

end WG.Descent

namespace WG.Statement
open WG.Descent WG.Law
universe u
variable {K : Type u} {d s : Nat}

-- The reduction by layers requires neither a
-- subexponential list of segments nor a Law.Model nor a matrix unit.
theorem reduceByLayers (F : FieldData K) (A : Fin s → Mat K d) (hd : 0 < d)
    (R : RankData (mm F) d)
    (layers : NoFreePair (mm F) A → ∀ r, 0 < r → r ≤ d →
      Nonempty (Layer F (mm F) A R.rank r (unitMat F d)))
    (groups : NoFreePair (mm F) A → ∃ k, PowerGroups R A k) :
    (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
    (NoFreePair (mm F) A ↔ Identity (mm F) A) := by
  refine ⟨⟨matrix_slow_noFree F,?_⟩,⟨?_,identity_noFree⟩⟩
  · intro nf
    exact slowByRank (mm_left F) R.bound R.zero (layers nf)
  · intro nf
    obtain ⟨k,hk⟩ := groups nf
    exact identityOfPowerGroups (mm_assoc F) (unitMat F d) (mm_left F) (mm_right F) hd hk

-- The original growth conjecture needs no uniform exponent as an input.
theorem growthByLayers
    (data : ∀ (K : Type u) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
      ∀ A : Fin s → Mat K d, NoFreePair (mm F) A →
      ∃ R : RankData (mm F) d, ∀ r, 0 < r → r ≤ d →
        Nonempty (Layer F (mm F) A R.rank r (unitMat F d))) :
    GrowthAlternative.{u} := by
  apply original_iff_remaining.mpr
  intro K F d s hd hs A nf
  obtain ⟨R,layers⟩ := data K F d s hd hs A nf
  exact slowByRank (mm_left F) R.bound R.zero layers
end WG.Statement



























/- Weighted growth in nilpotent groups.
   The noncommutative proof collects commutator trees, without graded quotients.
   G can be any group with enough deletion endomorphisms. -/
namespace WG

structure Gr (G : Type) where
  e : G
  m : G → G → G
  inv : G → G
  assoc : ∀ a b c, m (m a b) c = m a (m b c)
  left : ∀ x, m e x = x
  right : ∀ x, m x e = x
  rinv : ∀ x, m x (inv x) = e
  linv : ∀ x, m (inv x) x = e

namespace Gr
variable {G I : Type} (g : Gr G)
def br (x y : G) := g.m (g.m x y) (g.inv (g.m y x))

theorem slide (x y : G) : g.m x y = g.m (g.br x y) (g.m y x) := by
  unfold br
  rw [g.assoc, g.linv, g.right]

theorem brLeft (y : G) : g.br g.e y = g.e := by
  unfold br
  rw [g.left, g.right, g.rinv]

theorem brRight (x : G) : g.br x g.e = g.e := by
  unfold br
  rw [g.right, g.left, g.rinv]

structure Deletes (I : Type) where
  f : I → G → G
  one : ∀ i, f i g.e = g.e
  mul : ∀ i a b, f i (g.m a b) = g.m (f i a) (f i b)
  inv : ∀ i a, f i (g.inv a) = g.inv (f i a)

variable {g} (D : g.Deletes I)

theorem mapBr (i : I) (x y : G) :
    D.f i (g.br x y) = g.br (D.f i x) (D.f i y) := by
  unfold br
  rw [D.mul, D.mul, D.inv, D.mul]

-- Signed letters can be included in L. No finiteness assumption on L or I.
inductive Tree (g : Gr G) (L : G → Prop) : Nat → G → Prop
  | leaf {x} : L x → Tree g L 1 x
  | join {a b x y} : Tree g L a x → Tree g L b y → Tree g L (a+b) (g.br x y)

inductive Words (g : Gr G) (P : G → Prop) : G → Prop
  | empty : Words g P g.e
  | cons {x y} : P x → Words g P y → Words g P (g.m x y)

def Killed (s : List I) (x : G) : Prop := ∀ i ∈ s, D.f i x = g.e

open Classical in
noncomputable def hits (s : List I) (x : G) : Nat :=
  match s with
  | [] => 0
  | i :: t => (if D.f i x = x then 0 else 1) + hits t x

variable {D} {L : G → Prop} {s : List I} {x y : G} {n : Nat}

theorem hitBr (D : g.Deletes I) (s : List I) (x y : G) :
    hits D s (g.br x y) ≤ hits D s x + hits D s y := by
  induction s with
  | nil => simp [hits]
  | cons i t ih =>
    rw [hits, hits, hits]
    by_cases hx : D.f i x = x
    · by_cases hy : D.f i y = y
      · have hz : D.f i (g.br x y) = g.br x y := by rw [mapBr, hx, hy]
        rw [ite_eq_left hz, ite_eq_left hx, ite_eq_left hy]
        omega
      · rw [ite_eq_right hy, ite_eq_left hx]
        split <;> omega
    · rw [ite_eq_right hx]
      split <;> split <;> omega

theorem hitTree (cost : ∀ z, L z → hits D s z ≤ 1)
    (t : Tree g L n x) : hits D s x ≤ n := by
  induction t with
  | leaf h => exact cost _ h
  | join _ _ ih jh => exact Nat.le_trans (hitBr _ _ _ _) (Nat.add_le_add ih jh)

theorem allHit (h : Killed D s x) (hne : x ≠ g.e) : hits D s x = s.length := by
  induction s with
  | nil => rfl
  | cons i t ih =>
    have hi : D.f i x ≠ x := by rw [h i (by simp)]; exact Ne.symm hne
    have ht : Killed D t x := fun j hj => h j (by simp [hj])
    rw [hits, ite_eq_right hi, ih ht, List.length_cons, Nat.add_comm]

theorem dichotomy (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (t : Tree g L n x) (i : I) : D.f i x = x ∨ D.f i x = g.e := by
  induction t with
  | leaf h => exact basic i _ h
  | join _ _ ih jh =>
    rw [mapBr]
    rcases ih with a | a
    · rcases jh with b | b
      · left; rw [a,b]
      · right; rw [b,brRight]
    · right; rw [a,brLeft]

def Good (D : g.Deletes I) (L : G → Prop) (s : List I) (x : G) :=
  (∃ n, Tree g L n x) ∧ Killed D s x

theorem push {i : I} (a : Good D L s x) (b : Words g (Good D L (i::s)) y) :
    ∃ z, Words g (Good D L (i::s)) z ∧ g.m x y = g.m z x := by
  induction b with
  | empty => exact ⟨g.e, .empty, by rw [g.right,g.left]⟩
  | @cons u v hu _ ih =>
    obtain ⟨z,hz,eq⟩ := ih
    obtain ⟨m,hm⟩ := a.1
    obtain ⟨k,hk⟩ := hu.1
    have hbr : Good D L (i::s) (g.br x u) := by
      refine ⟨⟨m+k,.join hm hk⟩, ?_⟩
      intro j hj
      rw [mapBr,hu.2 j hj,brRight]
    refine ⟨_, .cons hbr (.cons hu hz), ?_⟩
    rw [← g.assoc x u v, slide g x u, g.assoc, g.assoc u x v, eq, g.assoc, g.assoc]

theorem peel (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (i : I) (w : Words g (Good D L s) x) :
    ∃ z, Words g (Good D L (i::s)) z ∧ x = g.m z (D.f i x) := by
  induction w with
  | empty => exact ⟨g.e,.empty, by rw [D.one,g.left]⟩
  | @cons u v hu _ ih =>
    obtain ⟨z,hz,eq⟩ := ih
    obtain ⟨_,ht⟩ := hu.1
    rcases dichotomy basic ht i with a | a
    · obtain ⟨r,hr,er⟩ := push hu hz
      refine ⟨r,hr,?_⟩
      rw [D.mul, a, ← g.assoc r, ← er, g.assoc, ← eq]
    · have h : Good D L (i::s) u := by
        refine ⟨hu.1, ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with e | e
        · subst j; exact a
        · exact hu.2 j e
      refine ⟨_,.cons h hz, ?_⟩
      rw [D.mul,a,g.left,g.assoc,← eq]

theorem collect (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (w : Words g L x) (h : Killed D s x) : Words g (Good D L s) x := by
  induction s with
  | nil =>
    induction w with
    | empty => exact .empty
    | cons a _ ih =>
      exact .cons ⟨⟨1,.leaf a⟩, by simp [Killed]⟩ (ih (by simp [Killed]))
  | cons i t ih =>
    obtain ⟨z,hz,eq⟩ := peel basic i (ih (fun j hj => h j (by simp [hj])))
    rw [h i (by simp),g.right] at eq
    exact eq.symm ▸ hz

theorem commonKernel {c : Nat} (deep : ∀ k z, c < k → Tree g L k z → z = g.e)
    (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (cost : ∀ z, L z → hits D s z ≤ 1) (many : c < s.length)
    (w : Words g L x) (h : Killed D s x) : x = g.e := by
  have kill : ∀ z, Good D L s z → z = g.e := by
    intro z hz
    obtain ⟨k,t⟩ := hz.1
    by_cases he : z = g.e
    · exact he
    · have bound := hitTree cost t
      rw [allHit hz.2 he] at bound
      exact deep _ _ (Nat.lt_of_lt_of_le many bound) t
  have aux : ∀ z, Words g (Good D L s) z → z = g.e := by
    intro z hz
    induction hz with
    | empty => rfl
    | cons a _ ih => rw [kill _ a, g.left, ih]
  exact aux _ (collect basic w h)

theorem separate {c : Nat} (deep : ∀ k z, c < k → Tree g L k z → z = g.e)
    (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (cost : ∀ z, L z → hits D s z ≤ 1) (many : c < s.length)
    (generated : Words g L (g.m x (g.inv y)))
    (same : ∀ i ∈ s, D.f i x = D.f i y) : x = y := by
  have h : Killed D s (g.m x (g.inv y)) := by
    intro i hi
    rw [D.mul,D.inv,same i hi,g.rinv]
  have hk := commonKernel deep basic cost many generated h
  have eq := congrArg (fun z => g.m z y) hk
  change g.m (g.m x (g.inv y)) y = g.m g.e y at eq
  rw [g.assoc,g.linv,g.right,g.left] at eq
  exact eq

end Gr
end WG


/- A single deletion panel. Records store the initial small run, and for each
   surviving large letter its label and the following small run. -/
namespace WG.Count

structure Rec (X G : Type) where
  len : Nat
  value : G
  rest : List (X × Nat × G)

variable {X G : Type}
def prepend (mul : G → G → G) (unit : G) (f : X → G)
    (kind : X → Nat) (a : X) (r : Rec X G) : Rec X G :=
  match kind a with
  | 0 => r
  | 1 => ⟨r.len+1,mul (f a) r.value,r.rest⟩
  | _+2 => ⟨0,unit,(a,r.len,r.value)::r.rest⟩

def encode (mul : G → G → G) (unit : G) (f : X → G) (kind : X → Nat) :
    List X → Rec X G
  | [] => ⟨0,unit,[]⟩
  | a::w => prepend mul unit f kind a (encode mul unit f kind w)

def tailVal (mul : G → G → G) (unit : G) (f : X → G) :
    List (X × Nat × G) → G
  | [] => unit
  | (a,_,v)::w => mul (f a) (mul v (tailVal mul unit f w))

def decode (mul : G → G → G) (unit : G) (f : X → G) (r : Rec X G) :=
  mul r.value (tailVal mul unit f r.rest)

def projection (mul : G → G → G) (unit : G) (f : X → G) (kind : X → Nat) :
    List X → G
  | [] => unit
  | a::w => if kind a = 0 then projection mul unit f kind w
            else mul (f a) (projection mul unit f kind w)

theorem reconstruct (mul : G → G → G) (unit : G)
    (left : ∀ a, mul unit a = a)
    (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (f : X → G) (kind : X → Nat) (w : List X) :
    decode mul unit f (encode mul unit f kind w) = projection mul unit f kind w := by
  induction w with
  | nil => exact left _
  | cons a w ih =>
    rw [encode, projection, ← ih]
    unfold decode prepend
    cases ha : kind a with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [assoc]
      | succ l => simp [tailVal,left]

def tailCost (wt : X → Nat) : List (X × Nat × G) → Nat
  | [] => 0
  | (a,k,_)::w => wt a + k + tailCost wt w

def cost (wt : X → Nat) (r : Rec X G) := r.len + tailCost wt r.rest
def total (wt : X → Nat) : List X → Nat
  | [] => 0
  | a::w => wt a + total wt w

theorem nonexpanding (mul : G → G → G) (unit : G)
    (f : X → G) (kind wt : X → Nat) (pos : ∀ x, 1 ≤ wt x) (w : List X) :
    cost wt (encode mul unit f kind w) ≤ total wt w := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons a w ih =>
    rw [encode, total]
    have hp := pos a
    unfold cost at *
    unfold prepend
    cases ha : kind a with
    | zero => simp only; omega
    | succ k =>
      cases k with
      | zero => simp only; omega
      | succ l => simp only [tailCost]; omega

-- A list of costs, one entry per choice, with repetitions for distinct choices.
def conv (F : Nat → Nat) (n : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => (if k ≤ n then F (n-k) else 0) + conv F n ks

-- Integer numerator for a truncated sum of (q/p)^k at common denominator p^n.
def mass (p q n : Nat) : List Nat → Nat
  | [] => 0
  | k::ks => (if k ≤ n then p^(n-k) * q^k else 0) + mass p q n ks

theorem convolve (F : Nat → Nat) (p q c : Nat)
    (bound : ∀ n, F n * q^n ≤ c * p^n) (n : Nat) (ks : List Nat) :
    conv F n ks * q^n ≤ c * mass p q n ks := by
  induction ks with
  | nil => simp [conv,mass]
  | cons k ks ih =>
    rw [conv,mass,Nat.add_mul,Nat.mul_add]
    apply Nat.add_le_add _ ih
    by_cases hk : k ≤ n
    · rw [ite_eq_left hk,ite_eq_left hk]
      have pw : q^n = q^(n-k)*q^k := by rw [← Nat.pow_add,Nat.sub_add_cancel hk]
      rw [pw,← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (bound _)
    · simp [hk]

-- records A B j n counts patterns small (large small)^t, 0 ≤ t ≤ j,
-- with total cost ≤ n. A includes the empty run once.
def records (A B : List Nat) : Nat → Nat → Nat
  | 0,n => conv (fun _ => 1) n A
  | j+1,n => conv (fun r => 1 + conv (records A B j) r B) n A

theorem geometric (A B : List Nat) (p q C : Nat) (hq : q ≤ p)
    (small : ∀ n, mass p q n A ≤ C * p^n)
    (large : ∀ n, (2*C) * mass p q n B ≤ p^n)
    (j n : Nat) : records A B j n * q^n ≤ (2*C)*p^n := by
  have base : ∀ m : Nat, 1 * q^m ≤ 1 * p^m := by
    intro m
    exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_left hq m)
  induction j generalizing n with
  | zero =>
    rw [records]
    apply Nat.le_trans (convolve (fun _ => 1) p q 1 base n A)
    rw [Nat.one_mul, Nat.mul_assoc]
    have h := small n
    omega
  | succ j ih =>
    rw [records]
    have step : ∀ r, (1 + conv (records A B j) r B) * q^r ≤ 2 * p^r := by
      intro r
      rw [Nat.add_mul]
      have h := Nat.le_trans (convolve _ p q (2*C) ih r B) (large r)
      have k := base r
      omega
    apply Nat.le_trans (convolve _ p q 2 step n A)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (small n)

end WG.Count

namespace WG.Count
variable {G X : Type}

-- Build an actual list of values. Duplicate entries are allowed.
noncomputable def chooseRuns (mul : G → G → G) (next : Nat → List G) (n : Nat) :
    List (Nat × G) → List G
  | [] => []
  | (k,x)::xs => (if k ≤ n then (next (n-k)).map (mul x) else []) ++ chooseRuns mul next n xs

theorem choose_size (mul : G → G → G) (next : Nat → List G)
    (n : Nat) (A : List (Nat × G)) :
    (chooseRuns mul next n A).length = conv (fun r => (next r).length) n (A.map Prod.fst) := by
  induction A with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨k,x⟩ := a
    rw [chooseRuns,List.length_append,ih,List.map_cons,conv]
    by_cases h : k ≤ n <;> simp [h]

theorem choose_mem (mul : G → G → G) (next : Nat → List G) (n k : Nat)
    (A : List (Nat × G)) (x y : G) (hx : (k,x) ∈ A) (hk : k ≤ n)
    (hy : y ∈ next (n-k)) : mul x y ∈ chooseRuns mul next n A := by
  induction A with
  | nil => simp at hx
  | cons a t ih =>
    obtain ⟨j,z⟩ := a
    rw [chooseRuns,List.mem_append]
    rcases List.mem_cons.mp hx with e|e
    · cases e
      left
      rw [ite_eq_left hk]
      exact List.mem_map.mpr ⟨y,hy,rfl⟩
    · exact Or.inr (ih e)

noncomputable def enumerate (mul : G → G → G) (unit : G)
    (A B : List (Nat × G)) : Nat → Nat → List G
  | 0,n => chooseRuns mul (fun _ => [unit]) n A
  | j+1,n => chooseRuns mul
      (fun r => unit :: chooseRuns mul (enumerate mul unit A B j) r B) n A

theorem exact_size (mul : G → G → G) (unit : G)
    (A B : List (Nat × G)) (j n : Nat) :
    (enumerate mul unit A B j n).length = records (A.map Prod.fst) (B.map Prod.fst) j n := by
  induction j generalizing n with
  | zero => rw [enumerate,choose_size,records]; rfl
  | succ j ih =>
    rw [enumerate,choose_size,records]
    have e : (fun r => (unit :: chooseRuns mul (enumerate mul unit A B j) r B).length) =
        (fun r => 1 + conv (records (A.map Prod.fst) (B.map Prod.fst) j) r (B.map Prod.fst)) := by
      funext r
      rw [List.length_cons,choose_size,Nat.add_comm]
      simp only [ih]
    rw [e]

def fits (f : X → G) (wt : X → Nat) (A B : List (Nat × G)) :
    List (X × Nat × G) → Prop
  | [] => True
  | (a,k,z)::t => (wt a,f a) ∈ B ∧ (k,z) ∈ A ∧ fits f wt A B t

theorem record_mem (mul : G → G → G) (unit : G) (f : X → G) (wt : X → Nat)
    (A B : List (Nat × G)) (j n k : Nat) (z : G) (t : List (X × Nat × G))
    (ha : (k,z) ∈ A) (ht : fits f wt A B t) (hj : t.length ≤ j)
    (hc : k + tailCost wt t ≤ n) :
    mul z (tailVal mul unit f t) ∈ enumerate mul unit A B j n := by
  induction j generalizing t n k z with
  | zero =>
    cases t with
    | cons b t => simp at hj
    | nil =>
      rw [enumerate,tailVal]
      exact choose_mem mul _ n k A z unit ha (by omega) (by simp)
  | succ j ih =>
    rw [enumerate]
    apply choose_mem mul _ n k A z _ ha (by omega)
    cases t with
    | nil => simp [tailVal]
    | cons b t =>
      obtain ⟨a,l,y⟩ := b
      rw [tailCost] at hc
      rw [List.length_cons] at hj
      rw [fits] at ht
      rw [tailVal]
      apply List.mem_cons.mpr
      right
      apply choose_mem mul _ (n-k) (wt a) B _ _ ht.1 (by omega)
      exact ih _ l y t ht.2.1 ht.2.2 (by omega) (by omega)

theorem cover_bound (mul : G → G → G) (unit : G)
    (A B : List (Nat × G)) (p q C : Nat) (hq : q ≤ p)
    (small : ∀ n, mass p q n (A.map Prod.fst) ≤ C * p^n)
    (large : ∀ n, (2*C) * mass p q n (B.map Prod.fst) ≤ p^n)
    (j n : Nat) : (enumerate mul unit A B j n).length * q^n ≤ (2*C)*p^n := by
  rw [exact_size]
  exact geometric _ _ _ _ _ hq small large j n
end WG.Count

namespace WG.Count
variable {X G I : Type} {g : Gr G}
def readWord (g : Gr G) (f : X → G) : List X → G
  | [] => g.e
  | a::w => g.m (f a) (readWord g f w)

-- A finite catalogue through radius n. The charging hypotheses for A and B
-- are used separately. closeSmall can be supplied by listing every small-run
-- length and value through n. No condition on the order of the catalogues.
structure Panel (g : Gr G) (f : X → G) (wt : X → Nat) (del : G → G)
    (n p q C : Nat) where
  kind : X → Nat
  action : ∀ a, del (f a) = if kind a = 0 then g.e else f a
  A : List (Nat × G)
  B : List (Nat × G)
  start : (0,g.e) ∈ A
  closeSmall : ∀ a l z, kind a = 1 → l < n → (l,z) ∈ A → (l+1,g.m (f a) z) ∈ A
  big : ∀ a, 2 ≤ kind a → wt a ≤ n → (wt a,f a) ∈ B
  smallMass : ∀ t, mass p q t (A.map Prod.fst) ≤ C * p^t
  tailMass : ∀ t, (2*C) * mass p q t (B.map Prod.fst) ≤ p^t

variable {f : X → G} {wt : X → Nat} {n p q C : Nat} {del : G → G}

theorem valid (P : Panel g f wt del n p q C) (pos : ∀ a, 1 ≤ wt a)
    (w : List X) (h : total wt w ≤ n) :
    let r := encode g.m g.e f P.kind w
    (r.len,r.value) ∈ P.A ∧ fits f wt P.A P.B r.rest ∧ r.rest.length ≤ total wt w := by
  induction w with
  | nil => exact ⟨P.start,True.intro,Nat.le_refl 0⟩
  | cons a w ih =>
    rw [total] at h
    have pa := pos a
    obtain ⟨ha,ht,hk⟩ := ih (by omega)
    have hl := nonexpanding g.m g.e f P.kind wt pos w
    unfold cost at hl
    simp only [encode,total,prepend]
    cases e : P.kind a with
    | zero => exact ⟨ha,ht,Nat.le_trans hk (by omega)⟩
    | succ t =>
      cases t with
      | zero =>
        exact ⟨P.closeSmall a _ _ e (by omega) ha,ht,Nat.le_trans hk (by omega)⟩
      | succ t =>
        refine ⟨P.start,⟨P.big a (by omega) (by omega),ha,ht⟩,?_⟩
        simp only [List.length_cons]
        omega

theorem panel_mem (D : g.Deletes I) (i : I) (P : Panel g f wt (D.f i) n p q C)
    (pos : ∀ a, 1 ≤ wt a) (w : List X) (h : total wt w ≤ n) :
    D.f i (readWord g f w) ∈ enumerate g.m g.e P.A P.B n n := by
  have eq : D.f i (readWord g f w) = projection g.m g.e f P.kind w := by
    clear h
    induction w with
    | nil => exact D.one _
    | cons a w ih =>
      rw [readWord,D.mul,P.action,ih,projection]
      split <;> simp [g.left]
  rw [eq,← reconstruct g.m g.e g.left g.assoc]
  obtain ⟨ha,ht,hj⟩ := valid P pos w h
  exact record_mem g.m g.e f wt _ _ n n _ _ _ ha ht (Nat.le_trans hj h)
    (Nat.le_trans (nonexpanding g.m g.e f P.kind wt pos w) h)

noncomputable def tuples (choices : I → List G) : List I → List (List G)
  | [] => [[]]
  | i::t => (choices i).flatMap (fun a => (tuples choices t).map (List.cons a))

theorem tuple_mem (choices : I → List G) (s : List I) (v : I → G)
    (h : ∀ i ∈ s, v i ∈ choices i) : s.map v ∈ tuples choices s := by
  induction s with
  | nil => simp [tuples]
  | cons i t ih =>
    rw [tuples,List.map_cons]
    exact List.mem_flatMap.mpr ⟨v i,h i (by simp),
      List.mem_map.mpr ⟨_,ih (fun j hj => h j (by simp [hj])),rfl⟩⟩

theorem tuple_bound (choices : I → List G) (s : List I) (a b : Nat)
    (h : ∀ i ∈ s, (choices i).length * a ≤ b) :
    (tuples choices s).length * a^s.length ≤ b^s.length := by
  induction s with
  | nil => simp [tuples]
  | cons i t ih =>
    have len : ∀ l : List G, (l.flatMap (fun x => (tuples choices t).map (List.cons x))).length =
        l.length * (tuples choices t).length := by
      intro l
      induction l with
      | nil => simp
      | cons x l e =>
        rw [List.flatMap_cons,List.length_append,List.length_map,e,List.length_cons,
            Nat.add_mul,Nat.one_mul,Nat.add_comm]
    rw [tuples,len,List.length_cons,Nat.pow_succ,Nat.pow_succ]
    have out := Nat.mul_le_mul (ih (fun j hj => h j (by simp [hj]))) (h i (by simp))
    exact Nat.le_trans (Nat.le_of_eq (show
      (choices i).length * (tuples choices t).length * (a ^ t.length * a) =
      (tuples choices t).length * a ^ t.length * ((choices i).length * a) by ac_rfl)) out

theorem eq_components (s : List I) (x y : I → G) (eq : s.map x = s.map y) :
    ∀ i ∈ s, x i = y i := by
  induction s with
  | nil => simp
  | cons j t ih =>
    rw [List.map_cons,List.map_cons,List.cons.injEq] at eq
    intro i hi
    rcases List.mem_cons.mp hi with e|e
    · subst i;exact eq.1
    · exact ih eq.2 i e

-- A code for every word in the radius-n ball, with exact separation and size bound.
theorem ballCode (D : g.Deletes I) (s : List I) (L : G → Prop) (c : Nat)
    (deep : ∀ k z, c < k → Gr.Tree g L k z → z = g.e)
    (basic : ∀ i z, L z → D.f i z = z ∨ D.f i z = g.e)
    (hit : ∀ z, L z → Gr.hits D s z ≤ 1) (many : c < s.length)
    (generated : ∀ v w, Gr.Words g L (g.m (readWord g f v) (g.inv (readWord g f w))))
    (C' : I → Nat) (maxC : ∀ i, C' i ≤ C)
    (P : ∀ i, Panel g f wt (D.f i) n p q (C' i)) (pos : ∀ a, 1 ≤ wt a) (hq : q ≤ p) :
    ∃ (code : List X → List G) (book : List (List G)),
      (∀ w, total wt w ≤ n → code w ∈ book) ∧
      (∀ v w, code v = code w → readWord g f v = readWord g f w) ∧
      book.length * (q^n)^s.length ≤ (2*C*p^n)^s.length := by
  let choices := fun i => enumerate g.m g.e (P i).A (P i).B n n
  refine ⟨fun w => s.map (fun i => D.f i (readWord g f w)),tuples choices s,?_,?_,?_⟩
  · exact fun w hw => tuple_mem _ _ _ (fun i _ => panel_mem D i (P i) pos w hw)
  · intro v w he
    exact Gr.separate deep basic hit many (generated v w) (eq_components s _ _ he)
  · exact tuple_bound _ _ _ _ (fun i _ => Nat.le_trans (cover_bound g.m g.e _ _ p q (C' i) hq
      (P i).smallMass (P i).tailMass n n) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (maxC i))))
end WG.Count

namespace WG.Count
variable {X H G R : Type} (h : Gr H) (g : Gr G)
-- A right-coset transducer. "output" is the new H-letter and "next"
-- is the next representative. Normality is unnecessary.
structure Rewrite (f : X → G) (R : Type) where
  start : R
  rep : R → G
  initial : rep start = g.e
  incl : H → G
  one : incl h.e = g.e
  mul : ∀ a b, incl (h.m a b) = g.m (incl a) (incl b)
  output : R × X → H
  next : R → X → R
  step : ∀ r x, g.m (rep r) (f x) = g.m (incl (output (r,x))) (rep (next r x))

variable {h g} {f : X → G}
def convert (T : Rewrite h g f R) : R → List X → List (R × X)
  | _,[] => []
  | r,x::w => (r,x) :: convert T (T.next r x) w

def finish (T : Rewrite h g f R) : R → List X → R
  | r,[] => r
  | r,x::w => finish T (T.next r x) w

theorem rewriteCost (T : Rewrite h g f R) (wt : X → Nat) (r : R) (w : List X) :
    total (fun z : R × X => wt z.2) (convert T r w) = total wt w := by
  induction w generalizing r with
  | nil => rfl
  | cons x w ih => rw [convert,total,ih,total]

theorem rewriteValue (T : Rewrite h g f R) (r : R) (w : List X) :
    g.m (T.rep r) (readWord g f w) =
    g.m (T.incl (readWord h T.output (convert T r w))) (T.rep (finish T r w)) := by
  induction w generalizing r with
  | nil => simp [readWord,convert,finish,g.right,T.one,g.left]
  | cons x w ih =>
    rw [readWord,← g.assoc,T.step,g.assoc,ih,convert,readWord,T.mul,g.assoc,finish]

theorem transferCode {Y : Type} (T : Rewrite h g f R) (rs : List R) (full : ∀ r, r ∈ rs)
    (n : Nat) (wt : X → Nat) (code : List (R × X) → Y) (book : List Y)
    (covered : ∀ w, total (fun z : R × X => wt z.2) w ≤ n → code w ∈ book)
    (sep : ∀ u v, code u = code v → readWord h T.output u = readWord h T.output v) :
    ∃ (enc : List X → R × Y) (B : List (R × Y)),
      (∀ w, total wt w ≤ n → enc w ∈ B) ∧
      (∀ u v, enc u = enc v → readWord g f u = readWord g f v) ∧
      B.length = rs.length * book.length := by
  let enc := fun w => (finish T T.start w, code (convert T T.start w))
  refine ⟨enc,rs.flatMap (fun r => book.map (Prod.mk r)),?_,?_,?_⟩
  · intro w hw
    exact List.mem_flatMap.mpr ⟨_,full (finish T T.start w),
      List.mem_map.mpr ⟨_,covered (convert T T.start w) (by rw [rewriteCost];exact hw),rfl⟩⟩
  · intro u v eq
    unfold enc at eq
    rw [Prod.mk.injEq] at eq
    have a := rewriteValue T T.start u
    have b := rewriteValue T T.start v
    rw [T.initial,g.left,eq.1,sep _ _ eq.2] at a
    rw [T.initial,g.left] at b
    exact a.trans b.symm
  · clear full
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
          Nat.add_mul,Nat.one_mul,Nat.add_comm]
end WG.Count




namespace WG.Count
variable {G X I : Type} (g : Gr G)

-- No quotient or universal mapping property is needed. The lifted group is
-- a power of the original group, indexed by Boolean masks of the labels.
abbrev Profile (X G : Type) := (X → Bool) → G
def powerGr (X : Type) : Gr (Profile X G) where
  e := fun _ => g.e
  m := fun x y r => g.m (x r) (y r)
  inv := fun x r => g.inv (x r)
  assoc := fun x y z => funext (fun r => g.assoc (x r) (y r) (z r))
  left := fun x => funext (fun r => g.left (x r))
  right := fun x => funext (fun r => g.right (x r))
  linv := fun x => funext (fun r => g.linv (x r))
  rinv := fun x => funext (fun r => g.rinv (x r))

def liftLabel (f : X → G) (a : X) : Profile X G :=
  fun r => if r a then g.e else f a

def erasers (hide : I → X → Bool) : (powerGr g X).Deletes I where
  f := fun i z r => z (fun a => hide i a || r a)
  one := fun _ => rfl
  mul := fun _ _ _ => rfl
  inv := fun _ _ => rfl

def Signed {H : Type} (h : Gr H) (a : X → H) (z : H) :=
  ∃ i, z = a i ∨ z = h.inv (a i)

theorem signedDiff {H : Type} (h : Gr H) (a : X → H) (v w : List X) :
    Gr.Words h (Signed h a) (h.m (readWord h a v) (h.inv (readWord h a w))) := by
  have tail : ∀ t y, Gr.Words h (Signed h a) y →
      Gr.Words h (Signed h a) (h.m (h.inv (readWord h a t)) y) := by
    intro t
    induction t with
    | nil =>
      intro y hy
      have ie : h.inv h.e = h.e := (h.left _).symm.trans (h.rinv _)
      rw [readWord,ie,h.left]; exact hy
    | cons i t ih =>
      intro y hy
      have invMul : ∀ b c, h.inv (h.m b c) = h.m (h.inv c) (h.inv b) := by
        intro b c
        have eq : h.m (h.m b c) (h.m (h.inv c) (h.inv b)) = h.e := by
          rw [h.assoc,← h.assoc c,h.rinv,h.left,h.rinv]
        calc
          _ = h.m (h.inv (h.m b c)) h.e := (h.right _).symm
          _ = _ := by rw [← eq,← h.assoc,h.linv,h.left]
      rw [readWord,invMul,h.assoc]
      exact ih _ (.cons ⟨i,.inr rfl⟩ hy)
  induction v with
  | nil =>
    have b := tail w _ .empty
    rw [h.right] at b
    rw [readWord,h.left]; exact b
  | cons i v ih =>
    rw [readWord,h.assoc]
    exact .cons ⟨i,.inl rfl⟩ ih

structure Filtration (c : Nat) where
  layer : Nat → G → Prop
  first : ∀ x, layer 1 x
  bracket : ∀ i j x y, layer i x → layer j y → layer (i+j) (g.br x y)
  stop : ∀ i x, c < i → layer i x → x = g.e

variable {g} {c : Nat}
theorem deepProfile (F : Filtration g c) {L : Profile X G → Prop}
    (k : Nat) (z : Profile X G) (hk : c < k) (t : Gr.Tree (powerGr g X) L k z) :
    z = (powerGr g X).e := by
  funext r
  apply F.stop k _ hk
  clear hk
  induction t with
  | leaf _ => exact F.first _
  | join _ _ ih jh => exact F.bracket _ _ _ _ ih jh

variable (g) (f : X → G) (hide : I → X → Bool)
theorem actionLabel (i : I) (a : X) :
    (erasers g hide).f i (liftLabel g f a) =
    if hide i a then (powerGr g X).e else liftLabel g f a := by
  funext r
  cases h : hide i a <;> simp [erasers,liftLabel,h,powerGr]

theorem signedAction (i : I) (z : Profile X G)
    (hz : Signed (powerGr g X) (liftLabel g f) z) :
    ∃ a, (erasers g hide).f i z = if hide i a then (powerGr g X).e else z := by
  obtain ⟨a,ha⟩ := hz
  refine ⟨a,?_⟩
  rcases ha with rfl | rfl
  · exact actionLabel g f hide i a
  · rw [(erasers g hide).inv,actionLabel]
    cases hide i a
    · rfl
    · let h := powerGr g X
      exact (h.left _).symm.trans (h.rinv _)

theorem hitBound (s : List I) (nd : s.Nodup)
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ a, hide i a = true → hide j a = true → i = j)
    (z : Profile X G) (hz : Signed (powerGr g X) (liftLabel g f) z) :
    Gr.hits (erasers g hide) s z ≤ 1 := by
  classical
  have fixed : ∃ a, ∀ i, hide i a = false → (erasers g hide).f i z = z := by
    obtain ⟨a,ha⟩ := hz
    refine ⟨a,?_⟩
    intro i hi
    rcases ha with rfl | rfl
    · rw [actionLabel,hi];rfl
    · rw [(erasers g hide).inv,actionLabel,hi];rfl
  obtain ⟨a,fix⟩ := fixed
  have zero : ∀ u : List I, (∀ j ∈ u, hide j a = false) → Gr.hits (erasers g hide) u z = 0 := by
    intro u
    induction u with
    | nil => intro _;rfl
    | cons i u ih =>
      intro b
      rw [Gr.hits,ite_eq_left (fix i (b i (by simp))),ih (fun j hj => b j (by simp [hj]))]
  induction s with
  | nil => exact Nat.zero_le _
  | cons i u ih =>
    obtain ⟨hi,hu⟩ := List.nodup_cons.mp nd
    rw [Gr.hits]
    cases h : hide i a with
    | false =>
      rw [ite_eq_left (fix i h),Nat.zero_add]
      exact ih hu (fun j hj k hk => dis j (by simp [hj]) k (by simp [hk]))
    | true =>
      have b : ∀ j ∈ u, hide j a = false := by
        intro j hj
        cases e : hide j a with
        | false => rfl
        | true =>
          have eq := dis i (by simp) j (by simp [hj]) a h e
          exact False.elim (hi (eq.symm ▸ hj))
      rw [zero u b]
      split <;> omega

theorem unmasked (w : List X) :
    readWord (powerGr g X) (liftLabel g f) w (fun _ => false) = readWord g f w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (g.m (f a)) ih

theorem profileCode {n p q C : Nat} {wt : X → Nat}
    (F : Filtration g c) (s : List I) (nd : s.Nodup) (many : c < s.length)
    (dis : ∀ i ∈ s, ∀ j ∈ s, ∀ a, hide i a = true → hide j a = true → i = j)
    (C' : I → Nat) (maxC : ∀ i, C' i ≤ C)
    (P : ∀ i, Panel (powerGr g X) (liftLabel g f) wt ((erasers g hide).f i) n p q (C' i))
    (pos : ∀ a, 1 ≤ wt a) (hq : q ≤ p) :
    ∃ (code : List X → List (Profile X G)) (book : List (List (Profile X G))),
      (∀ w, total wt w ≤ n → code w ∈ book) ∧
      (∀ v w, code v = code w → readWord g f v = readWord g f w) ∧
      book.length * (q^n)^s.length ≤ (2*C*p^n)^s.length := by
  let L := Signed (powerGr g X) (liftLabel g f)
  have basic : ∀ i z, L z → (erasers g hide).f i z = z ∨
      (erasers g hide).f i z = (powerGr g X).e := by
    intro i z hz
    obtain ⟨a,e⟩ := signedAction g f hide i z hz
    rw [e]
    split <;> simp
  obtain ⟨enc,b,h1,h2,h3⟩ := ballCode (erasers g hide) s L c (deepProfile F)
    basic (hitBound g f hide s nd dis) many (signedDiff _ _) C' maxC P pos hq
  refine ⟨enc,b,h1,?_,h3⟩
  intro v w eq
  rw [← unmasked g f v,← unmasked g f w,h2 v w eq]
end WG.Count



/- Axiom dependencies. -/







































/- A descending central series suffices. Here scale h means
   class at most h+1. This bound costs more masks, but does not need
   the stronger commutator theorem for the lower central series. -/
namespace WG.Count
variable {G : Type} {g : Gr G}

structure Series (g : Gr G) (h : Nat) where
  L : Nat → G → Prop
  start : ∀ x, L 0 x
  left : ∀ k x y, L k x → L (k+1) (g.br x y)
  right : ∀ k x y, L k y → L (k+1) (g.br x y)
  finish : ∀ k x, h < k → L k x → x = g.e

def ofSeries {h : Nat} (D : Series g h) : Filtration g (2^h) where
  layer := fun i x => ∃ k : Nat, i ≤ 2^k ∧ D.L k x
  first := fun x => ⟨0,Nat.le_refl _,D.start x⟩
  bracket := by
    rintro i j x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    by_cases hba : b ≤ a
    · have e : (2:Nat)^b ≤ 2^a := Nat.pow_le_pow_right (by decide) hba
      refine ⟨a+1,?_,D.left a x y hx⟩
      rw [Nat.pow_succ]
      omega
    · have hab : a ≤ b := by omega
      have e : (2:Nat)^a ≤ 2^b := Nat.pow_le_pow_right (by decide) hab
      refine ⟨b+1,?_,D.right b x y hy⟩
      rw [Nat.pow_succ]
      omega
  stop := by
    rintro i x hi ⟨k,hk,hx⟩
    apply D.finish k x _ hx
    by_cases e : k ≤ h
    · have a : (2:Nat)^k ≤ 2^h := Nat.pow_le_pow_right (by decide) e
      omega
    · omega

theorem seriesFilter {h : Nat} (D : Series g h) : Nonempty (Filtration g (2^h)) :=
  ⟨ofSeries D⟩
end WG.Count




/- From uniform panel families to strong subexponential growth.
   All estimates are over naturals. No real analysis library is needed. -/
namespace WG.Count
theorem closeRatio (s m q : Nat) (hq : 2^s * (m+1) ≤ q) :
    m * (q+1)^s < (m+1) * q^s := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at hq
    have step := ih (2*m) (Nat.le_trans
      (Nat.mul_le_mul_left (2^s) (show 2*m+1 ≤ 2*(m+1) by omega)) hq)
    have big : 2*m+1 ≤ q := by
      have h := Nat.mul_le_mul_right (2*(m+1)) (show 1 ≤ (2:Nat)^s from Nat.pow_pos (by decide))
      rw [Nat.one_mul] at h
      omega
    have tail : (2*m+1)*(q+1) ≤ (2*(m+1))*q := by
      rw [Nat.mul_succ,show 2*(m+1) = (2*m+1)+1 by omega,Nat.succ_mul (2*m+1)]
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := 2)
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (2*m*(q+1)^s)*(q+1) := by ac_rfl
      _ < ((2*m+1)*q^s)*(q+1) := Nat.mul_lt_mul_of_pos_right step (Nat.succ_pos _)
      _ = q^s*((2*m+1)*(q+1)) := by ac_rfl
      _ ≤ q^s*((2*(m+1))*q) := Nat.mul_le_mul_left _ tail
      _ = _ := by ac_rfl

theorem removeConstant (x y A n : Nat) (pos : 0 < x) (gap : x < y) (hn : A*x ≤ n) :
    A * x^n ≤ y^n := by
  have bern : ∀ j : Nat, (x+j)*x^j ≤ x*y^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have step : (x+(j+1))*x ≤ (x+j)*y := by
        rw [← Nat.add_assoc,Nat.succ_mul]
        have h := Nat.mul_le_mul_left (x+j) gap
        rw [Nat.mul_succ] at h
        omega
      rw [Nat.pow_succ,Nat.pow_succ]
      calc
        _ = ((x+(j+1))*x)*x^j := by ac_rfl
        _ ≤ ((x+j)*y)*x^j := Nat.mul_le_mul_right _ step
        _ = ((x+j)*x^j)*y := by ac_rfl
        _ ≤ (x*y^j)*y := Nat.mul_le_mul_right _ ih
        _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = (A*x)*x^n := by ac_rfl
    _ ≤ (x+n)*x^n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := bern n

variable {G X Y : Type} {g : Gr G} {f : X → G} {wt : X → Nat}

-- Exactly the nonempty words in the weighted ball, counted by value.
def InBall (g : Gr G) (f : X → G) (wt : X → Nat) (n : Nat) (z : G) : Prop :=
  ∃ w, w ≠ [] ∧ total wt w ≤ n ∧ readWord g f w = z

def StrongWeighted (g : Gr G) (f : X → G) (wt : X → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N, ∀ n : Nat, N ≤ n → ∃ l : List G,
    l.Nodup ∧ (∀ z, z ∈ l ↔ InBall g f wt n z) ∧ l.length * m^n ≤ (m+1)^n

theorem listBall (n : Nat) (code : List X → Y) (book : List Y)
    (cover : ∀ w, total wt w ≤ n → code w ∈ book)
    (sep : ∀ v w, code v = code w → readWord g f v = readWord g f w) :
    ∃ l : List G, l.Nodup ∧ (∀ z, z ∈ l ↔ InBall g f wt n z) ∧ l.length ≤ book.length := by
  classical
  let R := fun y z => ∃ w, w ≠ [] ∧ total wt w ≤ n ∧ code w = y ∧ readWord g f w = z
  have unique : ∀ y a b, R y a → R y b → a = b := by
    rintro y a b ⟨v,_,_,hv,rfl⟩ ⟨w,_,_,hw,rfl⟩
    exact sep v w (hv.trans hw.symm)
  have aux : ∀ b : List Y, ∃ l : List G, l.Nodup ∧ l.length ≤ b.length ∧
        (∀ z, z ∈ l ↔ ∃ y ∈ b, R y z) := by
    intro b
    induction b with
    | nil => exact ⟨[],by simp⟩
    | cons y t ih =>
      obtain ⟨l,nd,len,mem⟩ := ih
      by_cases new : ∃ z, R y z ∧ z ∉ l
      · obtain ⟨a,ha,fresh⟩ := new
        refine ⟨a::l,List.nodup_cons.mpr ⟨fresh,nd⟩,by simpa using len,?_⟩
        intro z
        rw [List.mem_cons,mem]
        constructor
        · rintro (rfl|⟨u,hu,h⟩)
          · exact ⟨y,by simp,ha⟩
          · exact ⟨u,by simp [hu],h⟩
        · rintro ⟨u,hu,h⟩
          rcases List.mem_cons.mp hu with rfl|h'
          · exact .inl (unique _ _ _ h ha)
          · exact .inr ⟨u,h',h⟩
      · refine ⟨l,nd,by rw [List.length_cons];omega,?_⟩
        intro z
        constructor
        · intro hz
          obtain ⟨u,hu,h⟩ := (mem z).mp hz
          exact ⟨u,by simp [hu],h⟩
        · rintro ⟨u,hu,h⟩
          rcases List.mem_cons.mp hu with rfl|h'
          · exact Classical.byContradiction (fun no => new ⟨z,h,no⟩)
          · exact (mem z).mpr ⟨u,h',h⟩
  obtain ⟨l,nd,len,mem⟩ := aux book
  refine ⟨l,nd,?_,len⟩
  intro z
  rw [mem]
  constructor
  · rintro ⟨_,_,w,hw,le,_,rfl⟩
    exact ⟨w,hw,le,rfl⟩
  · rintro ⟨w,hw,le,rfl⟩
    exact ⟨code w,cover w le,w,hw,le,rfl,rfl⟩

-- s is fixed before choosing q. Constants may depend on q but never on n.
theorem ratioLimit (s : Nat)
    (family : ∀ q : Nat, 0 < q → ∃ A : Nat, ∀ n : Nat,
      ∃ l : List G, l.Nodup ∧ (∀ z, z ∈ l ↔ InBall g f wt n z) ∧
        l.length * (q^n)^s ≤ A*((q+1)^n)^s) :
    StrongWeighted g f wt := by
  intro m hm
  let q := 2^s * (m+1)
  have hq : 0 < q := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
  obtain ⟨A,hA⟩ := family q hq
  let x := m*(q+1)^s
  have hx : 0 < x := Nat.mul_pos hm (Nat.pow_pos (Nat.succ_pos _))
  refine ⟨A*x,?_⟩
  intro n hn
  obtain ⟨l,nd,mem,bound⟩ := hA n
  refine ⟨l,nd,mem,?_⟩
  have last := removeConstant x ((m+1)*q^s) A n hx (closeRatio s m q (Nat.le_refl _)) hn
  have flip : ∀ a : Nat, (a^n)^s = (a^s)^n := by
    intro a
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm n s]
  rw [flip,flip] at bound
  unfold x at last
  rw [Nat.mul_pow,Nat.mul_pow (m+1)] at last
  have positive : 0 < (q^s)^n := Nat.pow_pos (Nat.pow_pos hq)
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    _ = (l.length*(q^s)^n)*m^n := by ac_rfl
    _ ≤ (A*((q+1)^s)^n)*m^n := Nat.mul_le_mul_right _ bound
    _ = A*(m^n*((q+1)^s)^n) := by ac_rfl
    _ ≤ (m+1)^n*(q^s)^n := last
    _ = _ := Nat.mul_comm _ _

def UniformPanels (g : Gr G) (f : X → G) (wt : X → Nat) (c : Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ (I : Type) (hide : I → X → Bool) (s : List I)
    (C : Nat) (C' : I → Nat), s.Nodup ∧ s.length = c+1 ∧
    (∀ i ∈ s, ∀ j ∈ s, ∀ a, hide i a = true → hide j a = true → i = j) ∧
    (∀ i, C' i ≤ C) ∧ ∀ n : Nat, Nonempty (∀ i,
      Panel (powerGr g X) (liftLabel g f) wt ((erasers g hide).f i) n (q+1) q (C' i))

theorem panelBooks {c : Nat} (F : Filtration g c) (pos : ∀ a, 1 ≤ wt a)
    (data : UniformPanels g f wt c) (q : Nat) (hq : 0 < q) :
    ∃ A : Nat, ∀ n : Nat,
      ∃ (code : List X → List (Profile X G)) (book : List (List (Profile X G))),
        (∀ w, total wt w ≤ n → code w ∈ book) ∧
        (∀ v w, code v = code w → readWord g f v = readWord g f w) ∧
        book.length * (q^n)^(c+1) ≤ A*((q+1)^n)^(c+1) := by
  obtain ⟨I,hide,s,C,C',nd,len,dis,maxC,p⟩ := data q hq
  refine ⟨(2*C)^(c+1),?_⟩
  intro n
  obtain ⟨P⟩ := p n
  have b := profileCode g f hide F s nd (by omega) dis C' maxC P pos (Nat.le_succ q)
  rw [len,Nat.mul_pow (2*C)] at b
  exact b

theorem weightedOfPanels {c : Nat} (F : Filtration g c) (pos : ∀ a, 1 ≤ wt a)
    (data : UniformPanels g f wt c) : StrongWeighted g f wt := by
  apply ratioLimit (c+1)
  intro q hq
  obtain ⟨A,hA⟩ := panelBooks F pos data q hq
  refine ⟨A,?_⟩
  intro n
  obtain ⟨code,b,cov,sep,bd⟩ := hA n
  obtain ⟨l,nd,mem,len⟩ := listBall n code b cov sep
  exact ⟨l,nd,mem,Nat.le_trans (Nat.mul_le_mul_right _ len) bd⟩

theorem virtualOfPanels {H R : Type} {h : Gr H} {k : Nat}
    (D : Series h k) (T : Rewrite h g f R) (rs : List R) (full : ∀ r, r ∈ rs)
    (pos : ∀ a, 1 ≤ wt a)
    (data : UniformPanels h T.output (fun z : R × X => wt z.2) (2^k)) :
    StrongWeighted g f wt := by
  apply ratioLimit (2^k+1)
  intro q hq
  obtain ⟨A,hA⟩ := panelBooks (ofSeries D) (fun z : R × X => pos z.2) data q hq
  refine ⟨rs.length*A,?_⟩
  intro n
  obtain ⟨code,b,cov,sep,bd⟩ := hA n
  obtain ⟨enc,B,cov',sep',size⟩ := transferCode T rs full n wt code b cov sep
  obtain ⟨l,nd,mem,len⟩ := listBall n enc B cov' sep'
  refine ⟨l,nd,mem,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_right _ len)
  rw [size,Nat.mul_assoc,Nat.mul_assoc rs.length A]
  exact Nat.mul_le_mul_left _ bd

end WG.Count














/- Connect the rational-rate conclusion in WG.Count to the
   cumulative cost and base-two formulation in WG.Descent. -/
namespace WG.Descent
open WG.Count
variable {G X : Type} {g : Gr G} {f : X → G} {wt : X → Nat}

theorem leastList (P : List G → Prop) (nonempty : ∃ l, P l) :
    ∃ l, P l ∧ ∀ u, P u → l.length ≤ u.length := by
  have aux : ∀ n : Nat, ∀ l, P l → List.length l ≤ n →
      ∃ t, P t ∧ ∀ u, P u → t.length ≤ u.length := by
    intro n
    induction n with
    | zero =>
      intro l hl le
      exact ⟨l,hl,fun _ _ => Nat.le_trans le (Nat.zero_le _)⟩
    | succ n ih =>
      intro l hl le
      by_cases shorter : ∃ u, P u ∧ List.length u < l.length
      · obtain ⟨u,hu,lt⟩ := shorter
        exact ih u hu (by omega)
      · exact ⟨l,hl,fun u hu => Nat.le_of_not_lt (fun lt => shorter ⟨u,hu,lt⟩)⟩
  obtain ⟨l,h⟩ := nonempty
  exact aux _ l h (Nat.le_refl _)

theorem coveredBall (strong : StrongWeighted g f wt) : Covered (InBall g f wt) := by
  let P := fun R (l : List G) => ∀ z, InBall g f wt R z → z ∈ l
  have any : ∀ R, ∃ l, P R l := by
    intro R
    obtain ⟨N,b⟩ := strong 1 (by decide)
    obtain ⟨l,_,mem,_⟩ := b (N+R) (by omega)
    refine ⟨l,?_⟩
    rintro z ⟨w,hw,le,v⟩
    exact (mem z).mpr ⟨w,hw,by omega,v⟩
  let C := fun R => Classical.choose (leastList (P R) (any R))
  have best : ∀ R, P R (C R) ∧ (∀ u, P R u → (C R).length ≤ u.length) :=
    fun R => Classical.choose_spec (leastList (P R) (any R))
  refine ⟨C,?_,?_⟩
  · intro h hh
    let m := (2:Nat)^h * (1+1)
    have pos : 0 < m := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have rate : (m+1)^h < 2 * m^h := by
      have b := closeRatio h 1 m (Nat.le_refl _)
      rw [Nat.one_mul] at b
      exact b
    obtain ⟨N,b⟩ := strong m pos
    refine ⟨N+1,?_⟩
    intro n hn R hr
    have enough : N ≤ h*n := by
      have b := Nat.mul_le_mul_right n hh
      rw [Nat.one_mul] at b
      omega
    obtain ⟨l,_,mem,bound⟩ := b (h*n) enough
    have le : (C R).length ≤ l.length := by
      apply (best R).2
      rintro z ⟨w,hw,c,v⟩
      exact (mem z).mpr ⟨w,hw,Nat.le_trans c hr,v⟩
    have ratePow : ((m+1)^h)^n < (2*m^h)^n := by
      exact Nat.pow_lt_pow_left rate (by omega)
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at ratePow
    have small := Nat.lt_of_le_of_lt bound ratePow
    exact Nat.lt_of_le_of_lt le (Nat.lt_of_mul_lt_mul_right small)
  · rintro k z ⟨w,hw,c,v⟩ R le
    exact (best R).1 z ⟨w,hw,Nat.le_trans c le,v⟩

abbrev Letters (L : Nat → G → Prop) := {p : Nat × G // L p.1 p.2}
def costOf {L : Nat → G → Prop} (a : Letters L) := a.val.1
def valOf {L : Nat → G → Prop} (a : Letters L) := a.val.2

theorem paidWord {L : Nat → G → Prop} {n : Nat} {z : G}
    (w : Paid g.m g.e L n z) :
    ∃ u : List (Letters L), total costOf u = n ∧ readWord g valOf u = z := by
  induction w with
  | empty => exact ⟨[],rfl,rfl⟩
  | @cons i j x y hx _ ih =>
    obtain ⟨u,t,v⟩ := ih
    refine ⟨⟨(i,x),hx⟩::u,?_,?_⟩
    · rw [total,t];rfl
    · rw [readWord,v];rfl

theorem transferOfStrong (g : Gr G)
    (answer : ∀ L : Nat → G → Prop, (∀ k x, L k x → 0 < k) → Covered L →
      StrongWeighted g (valOf (L := L)) costOf) : Weighted g.m g.e := by
  intro L pos hL
  obtain ⟨C,light,mem⟩ := coveredBall (answer L pos hL)
  refine ⟨_,lightCons light g.e,?_⟩
  intro k x hx R le
  obtain ⟨w,t,v⟩ := paidWord hx
  apply List.mem_cons.mpr
  by_cases hw : w = []
  · subst w
    exact .inl v.symm
  · exact .inr (mem k x ⟨w,hw,Nat.le_of_eq t,v⟩ R le)

-- The hypothesis supplies a construction of uniform catalogues
-- and finite-representative rewriting for the paid alphabet.
theorem transferOfPanels (g : Gr G)
    (build : ∀ L : Nat → G → Prop, (∀ k x, L k x → 0 < k) → Covered L →
      ∃ (H R : Type) (h : Gr H) (k : Nat) (_ : Series h k)
        (T : Rewrite h g (valOf (L := L)) R) (rs : List R),
        (∀ r, r ∈ rs) ∧ UniformPanels h T.output (fun z => costOf z.2) (2^k)) :
    Weighted g.m g.e := by
  apply transferOfStrong g
  intro L pos hL
  obtain ⟨H,R,h,k,D,T,rs,full,panels⟩ := build L pos hL
  exact virtualOfPanels D T rs full (fun a => pos _ _ a.property) panels
end WG.Descent








/- Unconditional growth result for generators of the form L_i R_i.
   A nonempty product records its two endpoint labels and a commutative
   product of transition scalars. All fields and zero factors are allowed. -/
namespace WG.Outer
open WG.Statement
universe u v w

def pairs {U : Type u} {V : Type v} {W : Type w}
    (xs : List U) (ys : List V) (f : U → V → W) : List W :=
  xs.flatMap fun x => ys.map (f x)

theorem pairsSize {U : Type u} {V : Type v} {W : Type w}
    (xs : List U) (ys : List V) (f : U → V → W) :
    (pairs xs ys f).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem pairsMem {U : Type u} {V : Type v} {W : Type w}
    {xs : List U} {ys : List V} (f : U → V → W)
    {x : U} {y : V} (hx : x ∈ xs) (hy : y ∈ ys) :
    f x y ∈ pairs xs ys f :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

variable {K : Type u} (F : FieldData K) {d s : Nat} {A : Fin s → Mat K d}
variable (l r : Fin s → Fin d → K)

noncomputable def edge (i j : Fin s) : K :=
  finiteSum F d (fun t => F.mul (r i t) (l j t))

def scalar : Option K → K
  | none => F.one
  | some z => z

def entry (i j : Fin s) (z : Option K) : Mat K d :=
  fun p q => F.mul (l i p) (F.mul (scalar F z) (r j q))

theorem single (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) (i : Fin s) :
    A i = entry F l r i i none := by
  funext p q
  rw [fac,entry,scalar,F.mulComm F.one,F.mulOne]

theorem scalarStep (z : Option K) (x : K) :
    scalar F (push F.mul x z) = F.mul x (scalar F z) := by
  cases z with
  | none => exact (F.mulOne x).symm
  | some _ => rfl

theorem prepend (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q))
    (i a b : Fin s) (z : Option K) :
    mm F (A i) (entry F l r a b z) = entry F l r i b (push F.mul (edge F l r i a) z) := by
  funext p q
  unfold mm entry edge
  rw [scalarStep,mulSum,mulSum,sumMul]
  apply congrArg (finiteSum F d)
  funext t
  simp only [fac,F.mulAssoc]

noncomputable def costs :=
  pairs (List.finRange s) (List.finRange s) (edge F l r)

theorem fits (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q))
    (n : Nat) (word : List (Fin s)) (pos : word ≠ []) (len : word.length ≤ n) :
    ∃ i j z, z ∈ poly F.mul n (costs F l r) ∧
      value (mm F) A word = some (entry F l r i j z) := by
  induction n generalizing word with
  | zero =>
    have e : word = [] := List.length_eq_zero_iff.mp (by omega)
    exact False.elim (pos e)
  | succ n ih =>
    cases word with
    | nil => exact False.elim (pos rfl)
    | cons i tail =>
      by_cases h : tail = []
      · subst tail
        exact ⟨i,i,none,poly_base _ _ _,congrArg some (single F l r fac i)⟩
      obtain ⟨a,b,z,hz,e⟩ := ih tail h (by simpa using len)
      have he : edge F l r i a ∈ costs F l r :=
        pairsMem _ (List.mem_finRange i) (List.mem_finRange a)
      have step := (poly_step F.mul F.mulAssoc F.mulComm n _ z hz).2 _ he
      refine ⟨i,b,_,step,?_⟩
      rw [value,e]
      exact congrArg some (prepend F l r fac i a b z)

-- Count the whole book, including repetitions. No equality test on K is used.
noncomputable def book (n : Nat) : List (Option (Mat K d)) :=
  pairs (pairs (List.finRange s) (List.finRange s) Prod.mk)
    (poly F.mul n (costs F l r)) (fun ij z => some (entry F l r ij.1 ij.2 z))

theorem bookSize (n : Nat) :
    (book F l r n).length = s*s * (n+1)^(s*s) := by
  unfold book costs
  rw [pairsSize,pairsSize,poly_size,pairsSize,List.length_finRange]

theorem bookCovers (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q))
    (n : Nat) (word : List (Fin s)) (pos : word ≠ []) (len : word.length ≤ n) :
    value (mm F) A word ∈ book F l r n := by
  obtain ⟨i,j,z,hz,e⟩ := fits F l r fac n word pos len
  rw [e]
  have h := pairsMem Prod.mk (List.mem_finRange i) (List.mem_finRange j)
  exact pairsMem (fun ij t => some (entry F l r ij.1 ij.2 t)) h hz

theorem outerSlow (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) :
    Subexponential (mm F) A := by
  intro h hh
  obtain ⟨N,dom⟩ := powDominates (s*s+1) h
  refine ⟨N+s*s,?_⟩
  intro n hn
  apply small_cover (mm F) A h n (book F l r (h*n)) _ (bookCovers F l r fac _)
  rw [bookSize,Nat.mul_comm (s*s)]
  have h1 := Nat.mul_le_mul_right n hh
  rw [Nat.one_mul] at h1
  have h2 := dom n (by omega)
  rw [Nat.pow_succ] at h2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) h2

theorem outerNoFree (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) :
    NoFreePair (mm F) A :=
  matrix_slow_noFree F (outerSlow F l r fac)

end WG.Outer











namespace WG.Outer
open WG.Statement
universe u
variable {K : Type u} (F : FieldData K) {d s : Nat} {A : Fin s → Mat K d}

-- All 2-by-2 minors vanish. The zero case has no pivot and is handled
-- separately. No division is ever performed by a zero entry.
theorem pivotFactor (X : Mat K d)
    (minor : ∀ p q u v, F.mul (X p q) (X u v) = F.mul (X p v) (X u q)) :
    ∃ l r : Fin d → K, ∀ p q, X p q = F.mul (l p) (r q) := by
  by_cases nz : ∃ u v, X u v ≠ F.zero
  · obtain ⟨u,v,h⟩ := nz
    refine ⟨fun p => X p v, fun q => F.mul (X u q) (F.inv (X u v)), ?_⟩
    intro p q
    rw [← F.mulAssoc, ← minor p q u v, F.mulAssoc, F.mulInv _ h, F.mulOne]
  · refine ⟨fun _ => F.zero, fun _ => F.zero, ?_⟩
    intro p q
    rw [zeroMul]
    exact Classical.byContradiction (fun ne => nz ⟨p,q,ne⟩)

theorem factorOfMinors
    (minors : ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q)) :
    ∃ l r : Fin s → Fin d → K, ∀ i p q, A i p q = F.mul (l i p) (r i q) := by
  have t := fun i => pivotFactor F (A i) (minors i)
  exact ⟨fun i => Classical.choose (t i),
         fun i => Classical.choose (Classical.choose_spec (t i)),
         fun i => Classical.choose_spec (Classical.choose_spec (t i))⟩

theorem minorsOfFactor (l r : Fin s → Fin d → K)
    (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) :
    ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q) := by
  intro i p q u v
  rw [fac,fac,fac,fac,F.mulAssoc,F.mulAssoc (l i p)]
  have e : ∀ a b c, F.mul a (F.mul b c) = F.mul c (F.mul b a) := by
    intro a b c
    rw [← F.mulAssoc,F.mulComm (F.mul a b),F.mulComm a b]
  exact congrArg (F.mul (l i p)) (e _ _ _)

theorem slowOfMinors
    (minors : ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q)) :
    Subexponential (mm F) A := by
  obtain ⟨l,r,h⟩ := factorOfMinors F minors
  exact outerSlow F l r h

theorem noFreeOfMinors
    (minors : ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q)) :
    NoFreePair (mm F) A :=
  matrix_slow_noFree F (slowOfMinors F minors)

end WG.Outer







namespace WG.OuterLaw
open WG.Statement
universe u
variable {K : Type u} (F : FieldData K) {d s : Nat}

def outer (l r : Fin d → K) : Mat K d := fun i j => F.mul (l i) (r j)
def scale (c : K) (x : Mat K d) : Mat K d := fun i j => F.mul c (x i j)
noncomputable def rowTimes (r : Fin d → K) (y : Mat K d) : Fin d → K :=
  fun j => finiteSum F d (fun k => F.mul (r k) (y k j))

-- Right multiplication may be arbitrary. The initial column stays unchanged.
theorem outer_mul (l r : Fin d → K) (y : Mat K d) :
    mm F (outer F l r) y = outer F l (rowTimes F r y) := by
  funext i j
  unfold mm outer rowTimes
  rw [sumMul]
  exact congrArg (finiteSum F d) (funext (fun k => F.mulAssoc _ _ _))

theorem row_outer (r l v : Fin d → K) (j : Fin d) :
    rowTimes F r (outer F l v) j =
      F.mul (finiteSum F d (fun k => F.mul (r k) (l k))) (v j) := by
  unfold rowTimes outer
  rw [mulSum]
  exact congrArg (finiteSum F d) (funext (fun k => (F.mulAssoc _ _ _).symm))

theorem outer_outer (l r a b : Fin d → K) :
    mm F (outer F l r) (outer F a b) =
      scale F (finiteSum F d (fun k => F.mul (r k) (a k))) (outer F l b) := by
  rw [outer_mul]
  funext i j
  change F.mul (l i) (rowTimes F r (outer F a b) j) =
      F.mul (finiteSum F d (fun k => F.mul (r k) (a k))) (F.mul (l i) (b j))
  rw [row_outer, ← F.mulAssoc, F.mulComm (l i), F.mulAssoc]

-- A rank-at-most-one sandwich is a scalar multiple of the outer product.
-- No nonzero hypothesis, division or choice of a pivot is needed.
theorem sandwich (l r : Fin d → K) (y : Mat K d) :
    mm F (mm F (outer F l r) y) (outer F l r) =
      scale F (finiteSum F d (fun k => F.mul (rowTimes F r y k) (l k))) (outer F l r) := by
  rw [outer_mul, outer_outer]

theorem scale_mul (c : K) (x y : Mat K d) :
    mm F (scale F c x) y = scale F c (mm F x y) := by
  funext i j
  unfold mm scale
  rw [sumMul]
  exact congrArg (finiteSum F d) (funext (fun k => F.mulAssoc _ _ _))

theorem scale_comm (a b : K) (x : Mat K d) :
    scale F a (scale F b x) = scale F b (scale F a x) := by
  funext i j
  unfold scale
  rw [← F.mulAssoc, F.mulComm a, F.mulAssoc]

-- The other two operands y and z need not themselves have low rank.
theorem sandwich_law (l r : Fin d → K) (y z : Mat K d) :
    mm F (mm F (mm F (mm F (outer F l r) y) (outer F l r)) z) (outer F l r) =
    mm F (mm F (mm F (mm F (outer F l r) z) (outer F l r)) y) (outer F l r) := by
  simp only [sandwich, scale_mul]
  exact scale_comm F _ _ _

variable {A : Fin s → Mat K d}

theorem member_outer (l r : Fin s → Fin d → K)
    (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) (x : Mat K d)
    (hx : member (mm F) A x) : ∃ a b : Fin d → K, x = outer F a b := by
  obtain ⟨w,hw,hv⟩ := hx
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons i t =>
    have hi : A i = outer F (l i) (r i) :=
      funext (fun p => funext (fun q => fac i p q))
    rw [value] at hv
    cases h : value (mm F) A t with
    | none =>
      rw [h] at hv
      exact ⟨l i,r i,(Option.some.inj hv).symm.trans hi⟩
    | some y =>
      rw [h] at hv
      refine ⟨l i,rowTimes F (r i) y,?_⟩
      have e : mm F (A i) y = x := Option.some.inj hv
      rw [← e,hi,outer_mul]

-- Substituting z = x gives the binary positive law xyxxx = xxxyx.
theorem outerIdentity (l r : Fin s → Fin d → K)
    (fac : ∀ i p q, A i p q = F.mul (l i p) (r i q)) : Identity (mm F) A := by
  refine ⟨[false,true,false,false,false],[false,false,false,true,false],
    by simp,by simp,by simp,?_⟩
  intro P hP
  obtain ⟨a,b,hx⟩ := member_outer F l r fac _ (hP false)
  simp only [value,hx]
  apply congrArg some
  simpa only [mm_assoc] using sandwich_law F a b (P true) (outer F a b)

end WG.OuterLaw













namespace WG.Statement
universe u
variable {K : Type u} {d s : Nat}

-- No group or growth premises. The generators may be singular,
-- noncommuting and zero. Check all their 2-by-2 minors.
theorem allOfVanishingMinors (F : FieldData K) (A : Fin s → Mat K d)
    (minors : ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q)) :
    Subexponential (mm F) A ∧ NoFreePair (mm F) A ∧ Identity (mm F) A := by
  obtain ⟨l,r,fac⟩ := WG.Outer.factorOfMinors F minors
  have slow := WG.Outer.outerSlow F l r fac
  exact ⟨slow,matrix_slow_noFree F slow,WG.OuterLaw.outerIdentity F l r fac⟩

theorem theoremB_rankAtMostOneGenerators (F : FieldData K) (A : Fin s → Mat K d)
    (minors : ∀ i p q u v, F.mul (A i p q) (A i u v) = F.mul (A i p v) (A i u q)) :
    (Subexponential (mm F) A ↔ NoFreePair (mm F) A) ∧
    (NoFreePair (mm F) A ↔ Identity (mm F) A) := by
  obtain ⟨h,n,i⟩ := allOfVanishingMinors F A minors
  exact ⟨⟨fun _ => n, fun _ => h⟩,⟨fun _ => i,fun _ => n⟩⟩
end WG.Statement







/- Discrete summability from an eventual bound at each rational exponential rate.
   The geometric estimate is proved entirely by multiplication in Nat. -/
namespace WG.Count
variable {G : Type}

def Rate (b : Nat → Nat) : Prop :=
  ∀ m : Nat, 0 < m → ∃ N, ∀ n : Nat, N ≤ n → b n * m^n ≤ (m+1)^n

def table (T : Nat → List G) (lo n : Nat) : List (Nat × G) :=
  (List.range (n+1)).flatMap (fun k =>
    if lo ≤ k then (T k).map (fun x => (k,x)) else [])

theorem tableMem {T : Nat → List G} {lo n k : Nat} {z : G} :
    (k,z) ∈ table T lo n ↔ lo ≤ k ∧ k ≤ n ∧ z ∈ T k := by
  rw [table,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,hm⟩
    rw [List.mem_range] at hi
    split at hm
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
      cases e
      exact ⟨by omega,by omega,hx⟩
    · contradiction
  · rintro ⟨hlo,hn,hz⟩
    refine ⟨k,List.mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left hlo]
    exact List.mem_map.mpr ⟨z,hz,rfl⟩

-- Reserve one notch of slack in the exponent to absorb a fixed multiplier.
theorem rateAbsorb {f : Nat → Nat} (h : Rate f) (A m : Nat) (hm : 0 < m) :
    ∃ N, ∀ n : Nat, N ≤ n → A * f n * m^n ≤ (m+1)^n := by
  obtain ⟨N,bound⟩ := h (m+1) (Nat.succ_pos _)
  let x := (m+2)*m
  let y := (m+1)*(m+1)
  have xp : 0 < x := Nat.mul_pos (Nat.succ_pos _) hm
  have xy : x < y := by
    unfold x y
    rw [Nat.mul_succ,Nat.succ_mul (m+1) m]
    omega
  refine ⟨N + A*x,?_⟩
  intro n hn
  have rate := bound n (by omega)
  have cut := removeConstant x y A n xp xy (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (m+1)^n from Nat.pow_pos (Nat.succ_pos _))
  calc
    _ = A * (f n * (m+1)^n) * m^n := by ac_rfl
    _ ≤ A * (m+2)^n * m^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rate)
    _ = A * x^n := by rw [Nat.mul_assoc,← Nat.mul_pow]
    _ ≤ y^n := cut
    _ = _ := Nat.mul_pow _ _ _

theorem rateEverywhere {f : Nat → Nat} (h : Rate f) (A m : Nat) (hm : 0 < m) :
    ∃ D, ∀ k : Nat, A * f k * m^k ≤ D * (m+1)^k := by
  obtain ⟨N,bound⟩ := rateAbsorb h A m hm
  have prefixBound : ∀ n : Nat, ∃ D : Nat, 1 ≤ D ∧ ∀ i, i < n → A * f i ≤ D := by
    intro n
    induction n with
    | zero => exact ⟨1,by omega,by intros;omega⟩
    | succ n ih =>
      obtain ⟨D,hD,hp⟩ := ih
      refine ⟨D+A*f n,by omega,?_⟩
      intro i hi
      by_cases e : i = n
      · subst i;omega
      · have := hp i (by omega)
        omega
  obtain ⟨D,hD,hp⟩ := prefixBound N
  refine ⟨D,?_⟩
  intro k
  by_cases e : k < N
  · exact Nat.mul_le_mul (hp _ e) (Nat.pow_le_pow_left (Nat.le_succ m) k)
  · have hs := Nat.mul_le_mul_right ((m+1)^k) hD
    rw [Nat.one_mul] at hs
    exact Nat.le_trans (bound k (by omega)) hs

theorem massAppend (p q t : Nat) (u v : List Nat) :
    mass p q t (u ++ v) = mass p q t u + mass p q t v := by
  induction u with
  | nil => simp [mass]
  | cons k u ih => rw [List.cons_append,mass,mass,ih,Nat.add_assoc]

theorem massLayer (p q t k : Nat) (l : List G) :
    mass p q t ((l.map (fun x => (k,x))).map Prod.fst) =
      l.length * (if k ≤ t then p^(t-k) * q^k else 0) := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    rw [List.map_cons,List.map_cons,mass,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem chargedLayer (q A D k t : Nat) (l : List G)
    (bound : A * (2*q+1) * l.length * (2*q+1)^k ≤ D * ((2*q+1)+1)^k) :
    A * mass (q+1) q t ((l.map (fun x => (k,x))).map Prod.fst) * (2*q+1)^(k+1)
      ≤ (2*q)^k * (D * (q+1)^t) := by
  rw [massLayer]
  by_cases e : k ≤ t
  · rw [ite_eq_left e,Nat.pow_succ (2*q+1)]
    have ratio : (2*q+1+1)*q = 2*q*(q+1) := by
      rw [Nat.mul_succ (2*q) q, Nat.succ_mul (2*q+1) q,Nat.succ_mul (2*q) q]
      omega
    calc
      _ = (A * (2*q+1) * l.length * (2*q+1)^k) * ((q+1)^(t-k)*q^k) := by ac_rfl
      _ ≤ (D * ((2*q+1)+1)^k) * ((q+1)^(t-k)*q^k) := Nat.mul_le_mul_right _ bound
      _ = D * (q+1)^(t-k) * (((2*q+1)+1)^k * q^k) := by ac_rfl
      _ = D * (q+1)^(t-k) * ((2*q)^k * (q+1)^k) := by
        rw [← Nat.mul_pow,ratio,Nat.mul_pow]
      _ = (2*q)^k * (D * ((q+1)^(t-k) * (q+1)^k)) := by ac_rfl
      _ = _ := by rw [← Nat.pow_add,Nat.sub_add_cancel e]
  · simp [e]

-- Invariant after k layers: A M b^k + a^k P ≤ P b^k, where b = a+1.
theorem massStep (A M L a P k : Nat)
    (old : A * M * (a+1)^k + a^k * P ≤ P*(a+1)^k)
    (next : A * L * (a+1)^(k+1) ≤ a^k * P) :
    A * (M+L) * (a+1)^(k+1) + a^(k+1) * P ≤ P*(a+1)^(k+1) := by
  calc
    _ = A*M*(a+1)^(k+1) + (A*L*(a+1)^(k+1) + a^(k+1)*P) := by
      rw [Nat.mul_add A, Nat.add_mul, Nat.add_assoc]
    _ ≤ A*M*(a+1)^(k+1) + (a^k*P + a^(k+1)*P) :=
      Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add next (Nat.le_refl _))
    _ = (A*M*(a+1)^k + a^k*P)*(a+1) := by
      rw [Nat.add_mul, Nat.mul_succ (a^k * P), Nat.pow_succ a, Nat.pow_succ (a+1),
        Nat.add_comm (a^k*P)]
      congr 1 <;> ac_rfl
    _ ≤ (P*(a+1)^k)*(a+1) := Nat.mul_le_mul_right _ old
    _ = _ := by rw [Nat.pow_succ,Nat.mul_assoc]

theorem tableBound (T : Nat → List G) (lo q A D : Nat)
    (bound : ∀ k, lo ≤ k →
      A * (2*q+1) * (T k).length * (2*q+1)^k ≤ D * ((2*q+1)+1)^k)
    (n t : Nat) :
    A * mass (q+1) q t ((table T lo n).map Prod.fst) ≤ D * (q+1)^t := by
  let layer := fun k => if lo ≤ k then (T k).map (fun x => (k,x)) else []
  let M := fun i => mass (q+1) q t (((List.range i).flatMap layer).map Prod.fst)
  let P := D * (q+1)^t
  have inv : ∀ i, A * M i * (2*q+1)^i + (2*q)^i * P ≤ P*(2*q+1)^i := by
    intro i
    induction i with
    | zero => simp [M,mass]
    | succ k ih =>
      let L := mass (q+1) q t ((layer k).map Prod.fst)
      have eq : M (k+1) = M k + L := by
        unfold M L
        rw [List.range_succ, List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
          List.append_nil,List.map_append,massAppend]
      rw [eq]
      apply massStep _ _ _ _ _ _ ih
      by_cases h : lo ≤ k
      · unfold L layer
        rw [ite_eq_left h]
        exact chargedLayer q A D k t (T k) (bound k h)
      · simp [L,layer,h,mass]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*q+1)^(n+1) from Nat.pow_pos (Nat.succ_pos _))
  exact Nat.le_trans (Nat.le_add_right _ _) (inv (n+1))

theorem totalMass (T : Nat → List G) (h : Rate (fun k => (T k).length)) (q : Nat) (hq : 0 < q) :
    ∃ C : Nat, ∀ n t, mass (q+1) q t ((table T 0 n).map Prod.fst) ≤ C*(q+1)^t := by
  obtain ⟨C,hC⟩ := rateEverywhere h (1 * (2*q+1)) (2*q+1) (Nat.lt_trans (Nat.mul_pos (by decide) hq) (Nat.lt_succ_self _))
  refine ⟨C,?_⟩
  intro n t
  simpa only [Nat.one_mul] using tableBound T 0 q 1 C (fun k _ => hC k) n t

theorem cutoffMass (T : Nat → List G) (h : Rate (fun k => (T k).length))
    (q : Nat) (hq : 0 < q) (C : Nat) :
    ∃ K : Nat, ∀ n t, (2*C)*mass (q+1) q t ((table T K n).map Prod.fst) ≤ (q+1)^t := by
  obtain ⟨K,hK⟩ := rateAbsorb h ((2*C)*(2*q+1)) (2*q+1) (Nat.lt_trans (Nat.mul_pos (by decide) hq) (Nat.lt_succ_self _))
  refine ⟨K,?_⟩
  intro n t
  have h' : ∀ k, K ≤ k →
      (2*C)*(2*q+1)*(T k).length*(2*q+1)^k ≤ 1*((2*q+1)+1)^k := by
    intro k hk
    rw [Nat.one_mul]
    exact hK k hk
  simpa only [Nat.one_mul] using tableBound T K q (2*C) 1 h' n t

end WG.Count












/- The all-radii Tiny condition is equivalent to the rational
   root-rate test even for nonmonotone sequences. -/
namespace WG.Count
open WG.Descent

-- Increase only the exponent of a ratio with numerator >= denominator.
theorem extendRatio {v b c k n : Nat} (le : b ≤ c) (h : v * b^k ≤ c^k) (kn : k ≤ n) :
    v * b^n ≤ c^n := by
  have a := Nat.mul_le_mul h (Nat.pow_le_pow_left le (n-k))
  rw [Nat.mul_assoc,← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le kn] at a
  exact a

theorem rateOfTiny {a : Nat → Nat} (h : Tiny a) : Rate a := by
  intro m hm
  let d := 2*m
  have hd : 0 < d := Nat.mul_pos (by decide) hm
  have two : 2*m^d ≤ (m+1)^d := removeConstant m (m+1) 2 d hm (Nat.lt_succ_self _) (Nat.le_refl _)
  obtain ⟨N,b⟩ := h (d*2) (Nat.mul_pos hd (by decide))
  refine ⟨d*(N+1),?_⟩
  intro n hn
  let t := n / d
  have eq : d*t + n % d = n := Nat.div_add_mod n d
  have rem : n % d < d := Nat.mod_lt n hd
  rw [Nat.mul_succ] at hn
  have ht : N+1 ≤ t := by
    by_cases e : t ≤ N
    · have last := Nat.mul_le_mul_left d e
      omega
    · omega
  have hr : n ≤ d*2*t := by
    have lower := Nat.mul_le_mul_left d (show 1 ≤ t by omega)
    rw [Nat.mul_one] at lower
    rw [Nat.mul_assoc, Nat.mul_comm 2 t,← Nat.mul_assoc]
    omega
  have small := b t (by omega) n hr
  have raised := Nat.pow_le_pow_left two t
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at raised
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt small))
    (extendRatio (Nat.le_succ m) raised (by omega))

theorem tinyOfRate {a : Nat → Nat} (h : Rate a) : Tiny a := by
  intro s _
  let m := 2^s * (1+1)
  have pos : 0 < m := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  obtain ⟨N,b⟩ := h m pos
  have finite : ∀ k, ∃ A, ∀ i : Nat, i ≤ k → a i ≤ A := by
    intro k
    induction k with
    | zero =>
      refine ⟨a 0,?_⟩
      intro i hi
      have e : i = 0 := by omega
      exact Nat.le_of_eq (congrArg a e)
    | succ k ih =>
      obtain ⟨A,hA⟩ := ih
      refine ⟨A+a (k+1),?_⟩
      intro i hi
      by_cases e : i = k+1
      · rw [e];omega
      · have prev := hA i (by omega)
        omega
  obtain ⟨A,hA⟩ := finite N
  obtain ⟨L,hL⟩ := tinyConst A 1 (by decide)
  refine ⟨L+1,?_⟩
  intro n hn R hr
  by_cases late : N ≤ R
  · have gap : (m+1)^s < 2 * m^s := by
      have e := closeRatio s 1 m (Nat.le_refl _)
      rw [Nat.one_mul] at e
      exact e
    have raised : ((m+1)^s)^n < (2*m^s)^n := Nat.pow_lt_pow_left gap (by omega)
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at raised
    have bound := extendRatio (Nat.le_succ m) (b R late) hr
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound raised)
  · exact Nat.lt_of_le_of_lt (hA R (by omega)) (hL n (by omega) 0 (Nat.zero_le _))

theorem rateDown {a b : Nat → Nat} (h : Rate b) (le : ∀ n, a n ≤ b n) : Rate a := by
  intro m hm
  obtain ⟨N,bound⟩ := h m hm
  exact ⟨N,fun n hn => Nat.le_trans (Nat.mul_le_mul_right _ (le n)) (bound n hn)⟩

theorem scaleRate {b : Nat → Nat} (h : Rate b) (c : Nat) : Rate (fun n => c * b n) :=
  rateOfTiny (tinyPair (tinyConst c) (tinyOfRate h)).2

inductive PolyBound : (Nat → Nat) → Prop where
  | const (c : Nat) : PolyBound (fun _ => c)
  | id : PolyBound (fun n => n)
  | add {a b} : PolyBound a → PolyBound b → PolyBound (fun n => a n + b n)
  | mul {a b} : PolyBound a → PolyBound b → PolyBound (fun n => a n * b n)

theorem polyRate {a : Nat → Nat} (h : PolyBound a) : Rate a := by
  apply rateOfTiny
  induction h with
  | const c => exact tinyConst c
  | id =>
    intro s _
    obtain ⟨N,hN⟩ := WG.Statement.powDominates 1 s
    refine ⟨N,?_⟩
    intro n hn R hr
    have b := hN n hn
    rw [Nat.pow_one] at b
    exact Nat.lt_of_le_of_lt (show R ≤ s*n+1 by omega) b
  | add _ _ ih jh => exact (tinyPair ih jh).1
  | mul _ _ ih jh => exact (tinyPair ih jh).2

end WG.Count









/- The usual lower central series, indexed so that lower 0 = gamma_1 = G.
   Generated is the subgroup closure, without any finiteness assumption. -/
namespace WG.Count
variable {G : Type} {g : Gr G}

inductive Generated (g : Gr G) (P : G → Prop) : G → Prop
  | one : Generated g P g.e
  | of_mem {x : G} : P x → Generated g P x
  | mul {x y : G} : Generated g P x → Generated g P y → Generated g P (g.m x y)
  | inv {x : G} : Generated g P x → Generated g P (g.inv x)

def lower (g : Gr G) : Nat → G → Prop
  | 0, _ => True
  | n+1, z => Generated g (fun t => ∃ x y, lower g n x ∧ g.br x y = t) z

def Nilpotent (g : Gr G) : Prop := ∃ c : Nat, ∀ x, lower g c x → x = g.e

theorem br_flip (g : Gr G) (x y : G) : g.br x y = g.inv (g.br y x) := by
  have cancels : g.m (g.br x y) (g.br y x) = g.e := by
    unfold Gr.br
    rw [g.assoc, ← g.assoc (g.inv (g.m y x)), g.linv, g.left, g.rinv]
  calc
    _ = g.m (g.br x y) g.e := (g.right _).symm
    _ = g.m (g.br x y) (g.m (g.br y x) (g.inv (g.br y x))) :=
      congrArg (g.m (g.br x y)) (g.rinv _).symm
    _ = _ := by rw [← g.assoc, cancels, g.left]

theorem lower_left {n : Nat} {x : G} (hx : lower g n x) (y : G) :
    lower g (n+1) (g.br x y) := by
  rw [lower]
  exact .of_mem ⟨x,y,hx,rfl⟩

theorem lower_right {n : Nat} {y : G} (hy : lower g n y) (x : G) :
    lower g (n+1) (g.br x y) := by
  rw [lower,br_flip g x y]
  exact .inv (.of_mem ⟨y,x,hy,rfl⟩)

theorem lower_step_trivial {n : Nat} (h : ∀ x, lower g n x → x = g.e) :
    ∀ x, lower g (n+1) x → x = g.e := by
  intro x hx
  rw [lower] at hx
  induction hx with
  | one => rfl
  | of_mem ht =>
    obtain ⟨u,v,hu,rfl⟩ := ht
    rw [h u hu,Gr.brLeft]
  | mul _ _ ha hb => rw [ha,hb,g.left]
  | inv _ ha =>
    rw [ha]
    exact (g.left _).symm.trans (g.rinv _)

theorem lower_finish {c : Nat} (h : ∀ x, lower g c x → x = g.e) (k : Nat) (hk : c ≤ k) :
    ∀ x, lower g k x → x = g.e := by
  induction k with
  | zero =>
    have e : c = 0 := by omega
    subst c
    exact h
  | succ k ih =>
    by_cases e : c = k+1
    · subst c
      exact h
    · exact lower_step_trivial (ih (by omega))

theorem seriesOfNilpotent (nilp : Nilpotent g) : ∃ k : Nat, Nonempty (Series g k) := by
  obtain ⟨c,hc⟩ := nilp
  refine ⟨c-1,⟨⟨lower g,?_,?_,?_,?_⟩⟩⟩
  · intro x
    rw [lower]
    exact True.intro
  · exact fun _ _ y hx => lower_left hx y
  · exact fun _ x _ hy => lower_right hy x
  · exact fun k x hk hx => lower_finish hc k (by omega) x hx

end WG.Count













/- A finite cover by right cosets suffices. Representatives need not be
   distinct. The identity is inserted as the initial state. -/
namespace WG.Count

structure FiniteIndex {H G : Type} (h : Gr H) (g : Gr G) where
  incl : H → G
  one : incl h.e = g.e
  mul : ∀ a b, incl (h.m a b) = g.m (incl a) (incl b)
  inj : ∀ x y, incl x = incl y → x = y
  reps : List G
  cover : ∀ x, ∃ a r, r ∈ reps ∧ g.m (incl a) r = x

theorem rewriteOfIndex {H G X : Type} {h : Gr H} {g : Gr G}
    (D : FiniteIndex h g) (f : X → G) :
    ∃ (R : Type) (_ : Rewrite h g f R) (rs : List R), ∀ r, r ∈ rs := by
  let l := g.e :: D.reps
  let R := {r : G // r ∈ l}
  have pick : ∀ z : R × X, ∃ b : H × R,
      g.m z.1.val (f z.2) = g.m (D.incl b.1) b.2.val := by
    intro z
    obtain ⟨a,r,hr,he⟩ := D.cover (g.m z.1.val (f z.2))
    exact ⟨(a,⟨r,List.mem_cons.mpr (.inr hr)⟩),he.symm⟩
  let select := fun z : R × X => Classical.choose (pick z)
  let T : Rewrite h g f R := {
    start := ⟨g.e,List.mem_cons.mpr (.inl rfl)⟩
    rep := fun r => r.val
    initial := rfl
    incl := D.incl
    one := D.one
    mul := D.mul
    output := fun z => (select z).1
    next := fun r x => (select (r,x)).2
    step := fun r x => Classical.choose_spec (pick (r,x)) }
  have lift : ∀ t : List G, ∃ L : List R, ∀ x : R, x.val ∈ t → x ∈ L := by
    intro t
    induction t with
    | nil => exact ⟨[],by simp⟩
    | cons a t ih =>
      obtain ⟨L,hL⟩ := ih
      by_cases ha : a ∈ l
      · refine ⟨⟨a,ha⟩::L,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · exact List.mem_cons.mpr (.inl (Subtype.ext e))
        · exact List.mem_cons.mpr (.inr (hL x e))
      · refine ⟨L,?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · exact False.elim (ha (e ▸ x.property))
        · exact hL x e
  obtain ⟨rs,hAll⟩ := lift l
  exact ⟨R,T,rs,fun r => hAll r r.property⟩

theorem trivialIndex {G : Type} (g : Gr G) : Nonempty (FiniteIndex g g) := by
  refine ⟨⟨fun x => x,rfl,fun _ _ => rfl,fun _ _ e => e,[g.e],?_⟩⟩
  intro x
  exact ⟨x,g.e,by simp,g.right x⟩

end WG.Count





/- Ordinary finite-alphabet growth from a terminating commutator
   series, by eliminating one generator at a time. -/
namespace WG.Collection
open WG.Count WG.Descent
variable {G : Type} (g : Gr G)

def depth : Nat → G → Prop
  | 0,x => x = g.e
  | n+1,x => ∀ a, depth n (g.br a x)

theorem deepen {d : Nat} {x : G} (h : depth g d x) : depth g (d+1) x := by
  induction d generalizing x with
  | zero =>
    change x = g.e at h
    subst x
    exact fun a => Gr.brRight g a
  | succ d ih => exact fun a => ih (x := g.br a x) (h a)

theorem fromSeries {k : Nat} (D : Series g k) (n i : Nat) (hi : k < i+n)
    (x : G) (hx : D.L i x) : depth g n x := by
  induction n generalizing i x with
  | zero => exact D.finish i x (by omega) hx
  | succ n ih =>
    intro a
    exact ih (i+1) (by omega) (g.br a x) (D.right _ _ _ hx)

theorem upPower {X : Type} {d : Nat} (x : Profile X G)
    (h : ∀ r, depth g d (x r)) : depth (powerGr g X) d x := by
  induction d generalizing x with
  | zero => exact funext (fun r => h r)
  | succ d ih =>
    intro a
    apply ih
    intro r
    exact h r (a r)

def val : List G → G := readWord g id
theorem cat (u v : List G) : val g (u++v) = g.m (val g u) (val g v) := by
  induction u with
  | nil => exact (g.left _).symm
  | cons x u ih =>
    change g.m x (val g (u++v)) = g.m (g.m x (val g u)) (val g v)
    rw [ih,g.assoc]

def pow (a : G) : Nat → G
  | 0 => g.e
  | k+1 => g.m (pow a k) a

def chain (a : G) : Nat → G → List G
  | 0,_ => []
  | d+1,x => x :: chain a d (g.br a x)

theorem chainDepth (a : G) (d : Nat) (x : G) (hx : depth g d x) :
    ∀ z ∈ chain g a d x, depth g d z := by
  induction d generalizing x with
  | zero => simp [chain]
  | succ d ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hr
    · exact hx
    · exact deepen g (ih (g.br a x) (hx a) z hr)

-- The preceding natural-number argument is an upper bound on k.
-- Commutators caused by passing one occurrence of a go down one depth.
theorem move (a : G) (d N : Nat) (x : G) (hx : depth g d x) (k : Nat) (hk : k ≤ N) :
    ∃ w : List G, (∀ z ∈ w, z ∈ chain g a d x) ∧
      w.length ≤ (N+1)^d ∧ g.m (pow g a k) x = g.m (val g w) (pow g a k) := by
  induction d generalizing k x with
  | zero =>
    change x = g.e at hx
    refine ⟨[],by simp,by simp,?_⟩
    change g.m (pow g a k) x = g.m g.e (pow g a k)
    rw [hx,g.right,g.left]
  | succ d ih =>
    have aux : ∀ j, j ≤ N → ∃ w : List G, (∀ z ∈ w, z ∈ chain g a (d+1) x) ∧
        w.length ≤ (N+1)^d*(j+1) ∧ g.m (pow g a j) x = g.m (val g w) (pow g a j) := by
      intro j
      induction j with
      | zero =>
        intro _
        refine ⟨[x],by simp [chain],?_,?_⟩
        · rw [Nat.mul_one]
          exact Nat.pow_pos (Nat.succ_pos _)
        · change g.m g.e x = g.m (g.m x g.e) g.e
          rw [g.left,g.right,g.right]
      | succ j prev =>
        intro hj
        obtain ⟨u,hu,lu,eu⟩ := ih (g.br a x) (hx a) j (by omega)
        obtain ⟨v,hv,lv,ev⟩ := prev (by omega)
        refine ⟨u++v,?_,?_,?_⟩
        · intro z hz
          rcases List.mem_append.mp hz with h | h
          · exact List.mem_cons.mpr (.inr (hu _ h))
          · exact hv _ h
        · rw [List.length_append,Nat.mul_succ _ (j+1)]
          omega
        · rw [pow,g.assoc,Gr.slide g a x,← g.assoc,eu,g.assoc,
              ← g.assoc (pow g a j) x,ev,cat]
          simp only [g.assoc]
    obtain ⟨w,b,l,v⟩ := aux k hk
    rw [Nat.pow_succ]
    exact ⟨w,b,Nat.le_trans l (Nat.mul_le_mul_left _ (by omega)),v⟩

def debris (a : G) (d : Nat) (S : List G) :=
  S.flatMap (fun x => chain g a d (g.br a x))

theorem debrisDepth (a : G) (d : Nat) (S : List G)
    (hS : ∀ x ∈ S, depth g (d+1) x) :
    ∀ x ∈ debris g a d S, depth g d x := by
  intro z hz
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp hz
  exact chainDepth g a d _ (hS x hx a) z e

theorem sweep (a : G) (d N : Nat) (S : List G)
    (hS : ∀ x ∈ S, depth g (d+1) x) (w : List G)
    (hw : ∀ z ∈ w, z ∈ a::S) (k : Nat) (hk : k+w.length ≤ N) :
    ∃ (u : List G) (j : Nat), (∀ z ∈ u, z ∈ S ++ debris g a d S) ∧
      u.length ≤ (N+1)^(d+1)*w.length ∧ j ≤ N ∧
      g.m (pow g a k) (val g w) = g.m (val g u) (pow g a j) := by
  induction w generalizing k with
  | nil =>
    refine ⟨[],k,by simp,by simp,by simp at hk;exact hk,?_⟩
    change g.m _ g.e = g.m g.e _
    rw [g.right,g.left]
  | cons x w ih =>
    rw [List.length_cons] at hk
    have rest : ∀ z ∈ w, z ∈ a :: S := fun z hz => hw z (by simp [hz])
    rcases List.mem_cons.mp (hw x (by simp)) with rfl | hx
    · obtain ⟨u,j,h,l,b,e⟩ := ih rest (k+1) (by omega)
      refine ⟨u,j,h,?_,b,?_⟩
      · rw [List.length_cons,Nat.mul_succ];omega
      · rw [pow,g.assoc] at e
        exact e
    · obtain ⟨u,j,h,l,b,e⟩ := ih rest k (by omega)
      obtain ⟨v,hv,lv,ev⟩ := move g a (d+1) N x (hS x hx) k (by omega)
      refine ⟨v++u,j,?_,?_,b,?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with z1 | z2
        · rcases List.mem_cons.mp (hv _ z1) with rfl | hbr
          · exact List.mem_append.mpr (.inl hx)
          · exact List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨x,hx,hbr⟩))
        · exact h _ z2
      · rw [List.length_append,List.length_cons,Nat.mul_succ];omega
      · change g.m _ (g.m x (val g w)) = _
        rw [← g.assoc,ev,g.assoc,e,cat,g.assoc]

def Short (S : List G) :=
  ∀ F : Nat → Nat, Tiny F → ∃ C : Nat → List G, Light C ∧
    ∀ n (w : List G), (∀ x ∈ w, x ∈ S) → w.length ≤ F n → val g w ∈ C n

theorem tinyPow {F : Nat → Nat} (h : Tiny F) (d : Nat) :
    Tiny (fun n => (F n)^d) := by
  induction d with
  | zero => simp only [Nat.pow_zero];exact tinyConst 1
  | succ d ih =>
    simp only [Nat.pow_succ]
    exact (tinyPair ih h).2

theorem tinyId : Tiny (fun n => n) := by
  intro h _
  obtain ⟨N,b⟩ := WG.Statement.powDominates 1 h
  refine ⟨N,?_⟩
  intro n hn R le
  have hi := b n hn
  rw [Nat.pow_one] at hi
  exact Nat.lt_of_le_of_lt (by omega : R ≤ h*n+1) hi

theorem shortZero (S : List G) (h : ∀ x ∈ S, depth g 0 x) : Short g S := by
  intro F _
  refine ⟨fun _ => [g.e],tinyConst 1,?_⟩
  intro n w hw _
  have aux : ∀ v : List G, (∀ x ∈ v, x ∈ S) → val g v = g.e := by
    intro v
    induction v with
    | nil => intro; rfl
    | cons x v ih =>
      intro hv
      change g.m x (val g v) = g.e
      have e : x = g.e := h x (hv x (by simp))
      rw [e,g.left]
      exact ih (fun y hy => hv _ (by simp [hy]))
  rw [aux w hw]
  simp

-- Remove one member of the top level. All new letters belong to lower
-- levels and the residual length is still tiny as a function of n.
theorem putBack (d : Nat) (a : G) (S : List G)
    (hS : ∀ x ∈ S, depth g (d+1) x)
    (short : Short g (S ++ debris g a d S)) : Short g (a::S) := by
  intro F ht
  have plus := (tinyPair ht (tinyConst 1)).1
  obtain ⟨C,light,mem⟩ := short _ (tinyPair (tinyPow plus (d+1)) ht).2
  let P := fun n => (List.range (F n+1)).map (pow g a)
  have p : Light P := by
    unfold Light P
    simp only [List.length_map,List.length_range]
    exact plus
  refine ⟨_,lightPairs g.m light p,?_⟩
  intro n w hw le
  obtain ⟨u,j,hu,lu,hj,e⟩ := sweep g a d (F n) S hS w hw 0 (by omega)
  rw [pow,g.left] at e
  rw [e]
  have ok : u.length ≤ (F n+1)^(d+1)*F n := Nat.le_trans lu (Nat.mul_le_mul_left _ le)
  exact pairMem g.m (mem n u hu ok) (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)

theorem finiteGrowth (d : Nat) (S : List G) (h : ∀ x ∈ S, depth g d x) :
    Short g S := by
  induction d generalizing S with
  | zero => exact shortZero g S h
  | succ d ih =>
    have sweepAll : ∀ U : List G, (∀ x ∈ U, depth g (d+1) x) →
        ∀ V : List G, (∀ x ∈ V, depth g d x) → Short g (U++V) := by
      intro U
      induction U with
      | nil =>
        intro _ V hv
        exact ih V hv
      | cons a U step =>
        intro hu V hv
        have hu' : ∀ x ∈ U, depth g (d+1) x :=
          fun x hx => hu _ (List.mem_cons.mpr (.inr hx))
        have ok : ∀ x ∈ U++V, depth g (d+1) x := by
          intro x hx
          rcases List.mem_append.mp hx with u|v
          · exact hu' _ u
          · exact deepen g (hv _ v)
        rw [List.cons_append]
        apply putBack g d a (U++V) ok
        rw [List.append_assoc]
        apply step hu'
        intro x hx
        rcases List.mem_append.mp hx with v|b
        · exact hv _ v
        · exact debrisDepth g a d _ ok _ b
    simpa using sweepAll S h [] (by simp)

-- Filtering a cover to the actual short products ensures that spurious
-- entries do not create obligations under prefixing.
theorem finiteTables (S : List G) (h : Short g S) :
    ∃ T : Nat → List G, Light T ∧ g.e ∈ T 0 ∧
      ∀ x ∈ S, ∀ l z, z ∈ T l → g.m x z ∈ T (l+1) := by
  classical
  obtain ⟨C,hC,mem⟩ := h _ tinyId
  let P := fun (n : Nat) (z : G) =>
    ∃ w : List G, (∀ x ∈ w, x ∈ S) ∧ w.length ≤ n ∧ val g w = z
  let T := fun n => (C n).filter (fun z => decide (P n z))
  have iffmem : ∀ n z, z ∈ T n ↔ P n z := by
    intro n z
    unfold T
    rw [List.mem_filter,decide_eq_true_eq]
    refine ⟨fun b => b.2,?_⟩
    rintro ⟨w,hw,l,rfl⟩
    exact ⟨mem n w hw l,⟨w,hw,l,rfl⟩⟩
  refine ⟨T,?_,(iffmem _ _).mpr ⟨[],by simp,by simp,rfl⟩,?_⟩
  · intro k hk
    obtain ⟨N,b⟩ := hC k hk
    refine ⟨N,?_⟩
    intro n hn R le
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (b n hn R le)
  · intro x hx l z hz
    obtain ⟨w,hw,b,rfl⟩ := (iffmem l z).mp hz
    apply (iffmem _ _).mpr
    refine ⟨x::w,?_,by simpa using b,rfl⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h'
    · exact hx
    · exact hw _ h'

theorem profileTables {k : Nat} (D : Series g k) {X : Type} (f : X → G) (S : List X) :
    ∃ T : Nat → List (Profile X G), Light T ∧ (powerGr g X).e ∈ T 0 ∧
    ∀ a ∈ S, ∀ l z, z ∈ T l →
      (powerGr g X).m (liftLabel g f a) z ∈ T (l+1) := by
  let H := powerGr g X
  let U := S.map (liftLabel g f)
  have deep : ∀ x ∈ U, depth H (k+1) x := by
    intro x _
    apply upPower
    intro r
    exact fromSeries g D _ 0 (by omega) _ (D.start _)
  obtain ⟨T,t,z,b⟩ := finiteTables H U (finiteGrowth H _ U deep)
  exact ⟨T,t,z,fun a ha => b _ (List.mem_map.mpr ⟨a,ha,rfl⟩)⟩

end WG.Collection



















/- Uniform panels from layer lists. All thresholds, constants and
   masks are fixed before the radius n is supplied. -/
namespace WG.Count
variable {X G : Type}

def intervalMask (wt : X → Nat) (lo hi : Nat) (a : X) : Bool :=
  decide (lo ≤ wt a ∧ wt a < hi)

def eraseInterval (g : Gr G) (wt : X → Nat) (lo hi : Nat) : Profile X G → Profile X G :=
  (erasers g (fun _ : Nat => intervalMask wt lo hi)).f 0

-- First choose the small-run constant. Only then choose the remote tail.
theorem nextInterval (g : Gr G) (f : X → G) (wt : X → Nat)
    (q : Nat) (hq : 0 < q) (K : Nat)
    (small : ∃ A : Nat → List (Profile X G), Rate (fun k => (A k).length) ∧
      (powerGr g X).e ∈ A 0 ∧
      ∀ a l z, wt a < K → z ∈ A l →
        (powerGr g X).m (liftLabel g f a) z ∈ A (l+1))
    (large : ∃ B : Nat → List (Profile X G), Rate (fun k => (B k).length) ∧
      ∀ a, liftLabel g f a ∈ B (wt a)) :
    ∃ C H : Nat, K < H ∧ ∀ n : Nat, Nonempty
      (Panel (powerGr g X) (liftLabel g f) wt (eraseInterval g wt K H) n (q+1) q C) := by
  obtain ⟨A,hA,init,step⟩ := small
  obtain ⟨B,hB,big⟩ := large
  obtain ⟨C,ca⟩ := totalMass A hA q hq
  obtain ⟨L,cb⟩ := cutoffMass B hB q hq C
  let H := K+L+1
  let kind := fun a => if wt a < K then 1 else if wt a < H then 0 else 2
  refine ⟨C,H,by unfold H; omega,?_⟩
  intro n
  refine ⟨⟨kind,?_,table A 0 n,table B L n,?_,?_,?_,ca n,cb n⟩⟩
  · intro a
    unfold eraseInterval
    rw [actionLabel]
    by_cases h : wt a < K
    · simp [intervalMask,kind,h,Nat.not_le.mpr h]
    · have ha : K ≤ wt a := by omega
      by_cases b : wt a < H <;> simp [intervalMask,kind,h,ha,b]
  · exact tableMem.mpr ⟨Nat.le_refl _,Nat.zero_le _,init⟩
  · intro a l z h hl hz
    have lt : wt a < K := by
      unfold kind at h
      split at h
      · assumption
      · split at h <;> contradiction
    exact tableMem.mpr ⟨Nat.zero_le _,hl,step a l z lt (tableMem.mp hz).2.2⟩
  · intro a h ha
    have hi : H ≤ wt a := by
      unfold kind at h
      split at h
      · omega
      · split at h <;> omega
    exact tableMem.mpr ⟨by unfold H at hi; omega,ha,big a⟩

theorem intervalBound (a : Nat → Nat) (c : Nat) : ∃ D, ∀ i, i ≤ c → a i ≤ D := by
  induction c with
  | zero =>
    refine ⟨a 0,?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ c ih =>
    obtain ⟨D,hD⟩ := ih
    refine ⟨D + a (c+1),?_⟩
    intro i hi
    by_cases b : i ≤ c
    · have h := hD i b
      omega
    · have e : i = c+1 := by omega
      rw [e]
      omega

theorem uniformFromTables (g : Gr G) (f : X → G) (wt : X → Nat) (c : Nat)
    (small : ∀ K : Nat, ∃ A : Nat → List (Profile X G), Rate (fun k => (A k).length) ∧
      (powerGr g X).e ∈ A 0 ∧
      ∀ a l z, wt a < K → z ∈ A l →
        (powerGr g X).m (liftLabel g f a) z ∈ A (l+1))
    (large : ∃ B : Nat → List (Profile X G), Rate (fun k => (B k).length) ∧
      ∀ a, liftLabel g f a ∈ B (wt a)) : UniformPanels g f wt c := by
  intro q hq
  have data := fun K => nextInterval g f wt q hq K (small K) large
  let coeff := fun K => Classical.choose (data K)
  let right := fun K => Classical.choose (Classical.choose_spec (data K))
  have spec : ∀ K, K < right K ∧ ∀ n : Nat, Nonempty
      (Panel (powerGr g X) (liftLabel g f) wt (eraseInterval g wt K (right K))
        n (q+1) q (coeff K)) :=
    fun K => Classical.choose_spec (Classical.choose_spec (data K))
  let lo : Nat → Nat := Nat.rec 1 (fun _ t => right t)
  have increase : ∀ i j : Nat, i < j → right (lo i) ≤ lo j := by
    intro i j h
    induction h with
    | refl => exact Nat.le_refl _
    | @step j _ ih => exact Nat.le_trans ih (Nat.le_of_lt (spec (lo j)).1)
  -- The unused natural indices copy index c. This makes the coefficient
  -- bound valid for every index, while distinctness is only needed on s.
  let start := fun i : Nat => lo (min i c)
  let hide := fun i : Nat => intervalMask wt (start i) (right (start i))
  obtain ⟨D,hD⟩ := intervalBound (fun i => coeff (lo i)) c
  refine ⟨Nat,hide,List.range (c+1),D,fun i => coeff (start i),
    List.nodup_range,List.length_range,?_,?_,?_⟩
  · intro i hi j hj a ha hb
    have bi := List.mem_range.mp hi
    have bj := List.mem_range.mp hj
    have ei : min i c = i := by omega
    have ej : min j c = j := by omega
    simp only [hide,start,intervalMask,decide_eq_true_eq,ei,ej] at ha hb
    by_cases u : i < j
    · have b := increase i j u
      omega
    by_cases v : j < i
    · have b := increase j i v
      omega
    omega
  · intro i
    exact hD (min i c) (Nat.min_le_right _ _)
  · intro n
    exact ⟨fun i => Classical.choice ((spec (start i)).2 n)⟩

end WG.Count






/- Final assembly. No tables, cutoffs, polynomial bounds or rewriting
   data occur as premises of TheoremA or sequenceProperty. -/
namespace WG.Count
open WG.Descent
variable {G H X R : Type} {g : Gr G} {h : Gr H} {wt : X → Nat}

def SmallAlphabet (wt : X → Nat) : Prop :=
  ∃ C : Nat → List X, Rate (fun n => (C n).length) ∧
    ∀ n a, wt a ≤ n → a ∈ C n

theorem buildPanels {k : Nat} (D : Series g k) (f : X → G)
    (costs : SmallAlphabet wt) (c : Nat) : UniformPanels g f wt c := by
  obtain ⟨C,rate,mem⟩ := costs
  apply uniformFromTables
  · intro K
    obtain ⟨T,light,start,close⟩ := WG.Collection.profileTables g D f (C K)
    exact ⟨T,rateOfTiny light,start,fun a l z ha hz =>
      close a (mem K a (Nat.le_of_lt ha)) l z hz⟩
  · refine ⟨fun n => (C n).map (liftLabel g f),?_,?_⟩
    · simp only [List.length_map]
      exact rate
    · intro a
      exact List.mem_map.mpr ⟨a,mem _ _ (Nat.le_refl _),rfl⟩

theorem finiteCopies (rs : List R) (full : ∀ r, r ∈ rs) (costs : SmallAlphabet wt) :
    SmallAlphabet (fun z : R × X => wt z.2) := by
  obtain ⟨C,rate,mem⟩ := costs
  refine ⟨fun n => pairs Prod.mk rs (C n),?_,?_⟩
  · simp only [pairSize]
    exact scaleRate rate rs.length
  · rintro n ⟨r,x⟩ hx
    exact pairMem Prod.mk (full r) (mem n x hx)

-- An actual nilpotent group mapped injectively into G, with finitely many
-- right cosets covering G. No normality or finite generation is required.
def VirtuallyNilpotent (g : Gr G) : Prop :=
  ∃ (H : Type) (h : Gr H), Nilpotent h ∧ Nonempty (FiniteIndex h g)

theorem nilpotentIsVirtual (a : Nilpotent g) : VirtuallyNilpotent g :=
  ⟨G,g,a,trivialIndex g⟩

abbrev Label (b : Nat → Nat) := Sigma (fun k : Nat => Fin (b (k+1)))
def weight (b : Nat → Nat) (a : Label b) := a.1+1
def cumulative (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cumulative b n + b (n+1)

def labels (b : Nat → Nat) : Nat → List (Label b)
  | 0 => []
  | n+1 => labels b n ++ (List.finRange (b (n+1))).map (fun i => ⟨n,i⟩)

theorem labelsLength (b : Nat → Nat) (n : Nat) : (labels b n).length = cumulative b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [labels,List.length_append,ih,List.length_map,List.length_finRange,cumulative]

theorem labelsCover (b : Nat → Nat) (n : Nat) (a : Label b) (ha : weight b a ≤ n) :
    a ∈ labels b n := by
  obtain ⟨k,i⟩ := a
  change k+1 ≤ n at ha
  induction n with
  | zero => omega
  | succ n ih =>
    rw [labels]
    apply List.mem_append.mpr
    by_cases e : k = n
    · subst k
      exact .inr (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    · exact .inl (ih (by omega))

theorem labelSmall (b : Nat → Nat) (h : Rate (cumulative b)) :
    SmallAlphabet (weight b) := by
  refine ⟨labels b,?_,labelsCover b⟩
  simp only [labelsLength]
  exact h

end WG.Count
















namespace WG.Descent
open WG.Count WG.Statement WG.Law

-- A list covering the ambient type gives a list, no longer, covering
-- exactly those of its occurrences satisfying a predicate.
theorem subtypeList {Y : Type} (P : Y → Prop) (l : List Y) :
    ∃ v : List {y // P y}, v.length ≤ l.length ∧
      ∀ x : {y // P y}, x.val ∈ l → x ∈ v := by
  induction l with
  | nil => exact ⟨[],Nat.le_refl _,by simp⟩
  | cons a t ih =>
    obtain ⟨v,hv,mem⟩ := ih
    by_cases ha : P a
    · refine ⟨⟨a,ha⟩::v,by simpa using hv,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|h
      · exact List.mem_cons.mpr (.inl (Subtype.ext e))
      · exact List.mem_cons.mpr (.inr (mem _ h))
    · refine ⟨v,Nat.le_trans hv (Nat.le_succ _),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|h
      · exact False.elim (ha (e ▸ x.property))
      · exact mem _ h

theorem paidAlphabet {G : Type} {L : Nat → G → Prop} (covers : Covered L) :
    SmallAlphabet (costOf (L := L)) := by
  obtain ⟨C,light,mem⟩ := covers
  let P := fun a : Nat × G => L a.1 a.2
  let V := fun n => pairs Prod.mk (List.range (n+1)) (C n)
  let D := fun n => Classical.choose (subtypeList P (V n))
  have cnt : Light (fun n => List.range (n+1)) := by
    unfold Light
    simp only [List.length_range]
    exact (tinyPair WG.Collection.tinyId (tinyConst 1)).1
  have hv : Light V := lightPairs Prod.mk cnt light
  refine ⟨D,?_,?_⟩
  · exact rateDown (rateOfTiny hv)
      (fun n => (Classical.choose_spec (subtypeList P (V n))).1)
  · intro n a ha
    apply (Classical.choose_spec (subtypeList P (V n))).2 a
    change a.val.1 ≤ n at ha
    exact pairMem Prod.mk (List.mem_range.mpr (Nat.lt_succ_of_le ha))
      (mem _ _ a.property n ha)

end WG.Descent










/- Products of nonempty chains of ideal blocks in a Rees matrix semigroup
   with zero. A nonzero transition charges its two incident blocks.
   Encode the outgoing block coordinate on that edge, and keep the final
   block separately. No extra group letter is needed for each block. -/
namespace WG.Ideal
open WG.Statement WG.Descent WG.Count
variable {M X G Y : Type}

inductive Chain (m : M → M → M) (B : Nat → M → Prop) : Nat → M → Prop
  | one {i x} : B i x → Chain m B i x
  | more {i j x y} : B i x → Chain m B j y → Chain m B (i+j) (m x y)

def reesMul (g : Gr G) (P : Y → X → Option G) :
    Option (X × G × Y) → Option (X × G × Y) → Option (X × G × Y)
  | none, _ => none
  | some _, none => none
  | some (i,a,j), some (k,b,l) =>
    match P j k with
    | none => none
    | some s => some (i,g.m a (g.m s b),l)

theorem reesRightZero (g : Gr G) (P : Y → X → Option G) (z : Option (X × G × Y)) :
    reesMul g P z none = none := by
  cases z <;> rfl

-- The default coordinate is immaterial on a path that has hit zero.
def edgeLabel (g : Gr G) (P : Y → X → Option G) :
    Option (X × G × Y) → Option (X × G × Y) → G
  | some (_,a,j), some (k,_,_) =>
    match P j k with
    | none => g.e
    | some s => g.m a s
  | _, _ => g.e

def restore (g : Gr G) :
    Option (X × G × Y) → G → Option (X × G × Y) → Option (X × G × Y)
  | some (i,_,_), t, some (_,b,l) => some (i,g.m t b,l)
  | _, _, _ => none

theorem restoreOne (g : Gr G) (z : Option (X × G × Y)) :
    restore g z g.e z = z := by
  cases z with
  | none => rfl
  | some z =>
    obtain ⟨i,a,j⟩ := z
    simp only [restore,g.left]

theorem restoreStep (g : Gr G) (P : Y → X → Option G)
    (x u z : Option (X × G × Y)) (t : G) :
    reesMul g P x (restore g u t z) = none ∨
    reesMul g P x (restore g u t z) = restore g x (g.m (edgeLabel g P x u) t) z := by
  cases x with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨i,a,j⟩ := x
    cases u with
    | none => exact .inl rfl
    | some u =>
      obtain ⟨k,b,l⟩ := u
      cases z with
      | none => exact .inl rfl
      | some z =>
        obtain ⟨p,c,q⟩ := z
        cases h : P j k with
        | none =>
          left
          simp only [restore,reesMul,h]
        | some s =>
          right
          simp only [restore,reesMul,edgeLabel,h,g.assoc]

variable {m : M → M → M} {I : M → Prop} {B : Nat → M → Prop}

-- No global injectivity or surjectivity of f is requested.
theorem chainWalk (g : Gr G) (P : Y → X → Option G) (f : M → Option (X × G × Y))
    (closed : ∀ x y, I x → I y → I (m x y))
    (hom : ∀ x y, I x → I y → f (m x y) = reesMul g P (f x) (f y))
    (inside : ∀ i x, B i x → I x)
    {n : Nat} {z : M} (hz : Chain m B n z) :
    I z ∧ (f z = none ∨ ∃ i a b t,
      Walk B (fun x y => edgeLabel g P (f x) (f y)) g.m g.e n i a b t ∧
      f z = restore g (f a) t (f b)) := by
  induction hz with
  | @one i x h =>
    exact ⟨inside i x h,.inr ⟨i,x,x,g.e,.single h,(restoreOne g (f x)).symm⟩⟩
  | @more i j x y hx _ ih =>
    obtain ⟨hy,r⟩ := ih
    have h := inside i x hx
    refine ⟨closed x y h hy,?_⟩
    rw [hom x y h hy]
    rcases r with zero | ⟨k,a,b,t,w,eq⟩
    · left
      rw [zero,reesRightZero]
    · rw [eq]
      rcases restoreStep g P (f x) (f a) (f b) t with zero | step
      · exact .inl zero
      · exact .inr ⟨i,x,b,_,.step hx w,step⟩


end WG.Ideal












/- A Rees quotient is represented by the IMAGE of collapse in Option M.
   Redundant some x with x in I are never generated by the projected
   alphabet. The outer Option in value still distinguishes the empty word
   (none) from a nonempty word in the ideal (some none). -/
namespace WG.Ideal
open WG.Statement
variable {M : Type} {I : M → Prop} {m : M → M → M}

open Classical in
noncomputable def collapse {M : Type} (I : M → Prop) (x : M) : Option M :=
  if I x then none else some x

noncomputable def quotMul {M : Type} (m : M → M → M) (I : M → Prop) :
    Option M → Option M → Option M
  | none, _ => none
  | some _, none => none
  | some x, some y => collapse I (m x y)

theorem collapseIn {x : M} (h : I x) : collapse I x = none := by
  simp [collapse,h]

theorem collapseOut {x : M} (h : ¬ I x) : collapse I x = some x := by
  simp [collapse,h]

theorem collapseSep (x y : M) (hx : ¬ I x) (hy : ¬ I y)
    (eq : collapse I x = collapse I y) : x = y := by
  rw [collapseOut hx,collapseOut hy] at eq
  exact Option.some.inj eq

theorem collapseEq (x y : M) :
    collapse I x = collapse I y ↔ x = y ∨ (I x ∧ I y) := by
  constructor
  · intro h
    by_cases hx : I x
    · by_cases hy : I y
      · exact .inr ⟨hx,hy⟩
      · rw [collapseIn hx,collapseOut hy] at h
        contradiction
    · by_cases hy : I y
      · rw [collapseOut hx,collapseIn hy] at h
        contradiction
      · exact .inl (collapseSep x y hx hy h)
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · rw [collapseIn hx,collapseIn hy]

theorem collapseHom (ideal : ∀ x y, I x ∨ I y → I (m x y)) (x y : M) :
    collapse I (m x y) = quotMul m I (collapse I x) (collapse I y) := by
  by_cases hx : I x
  · rw [collapseIn hx,collapseIn (ideal x y (.inl hx))]
    rfl
  rw [collapseOut hx]
  by_cases hy : I y
  · rw [collapseIn hy,collapseIn (ideal x y (.inr hy))]
    rfl
  rw [collapseOut hy]
  rfl

-- Associativity even on the redundant ambient points of Option M.
theorem quotAssoc (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (ideal : ∀ x y, I x ∨ I y → I (m x y)) (x y z : Option M) :
    quotMul m I (quotMul m I x y) z = quotMul m I x (quotMul m I y z) := by
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      cases z with
      | none => cases h : quotMul m I (some x) (some y) <;> rfl
      | some z =>
        have left : ∀ a b, quotMul m I (collapse I a) (some b) = collapse I (m a b) := by
          intro a b
          by_cases h : I a
          · rw [collapseIn h,collapseIn (ideal a b (.inl h))]
            rfl
          · rw [collapseOut h]
            rfl
        have right : ∀ a b, quotMul m I (some a) (collapse I b) = collapse I (m a b) := by
          intro a b
          by_cases h : I b
          · rw [collapseIn h,collapseIn (ideal a b (.inr h))]
            rfl
          · rw [collapseOut h]
            rfl
        change quotMul m I (collapse I (m x y)) (some z) =
          quotMul m I (some x) (collapse I (m y z))
        rw [left,right,assoc]

theorem collapseWord {X : Type} (ideal : ∀ x y, I x ∨ I y → I (m x y))
    (A : X → M) (w : List X) :
    Option.map (collapse I) (value m A w) =
      value (quotMul m I) (fun i => collapse I (A i)) w :=
  valueMap (collapse I) (collapseHom ideal) A w

-- This identifies the generated quotient semigroup exactly, even if
-- I is empty or all of M. No ambient surjectivity is assumed.
theorem collapseMember {s : Nat} (ideal : ∀ x y, I x ∨ I y → I (m x y))
    (A : Fin s → M) (z : Option M) :
    member (quotMul m I) (fun i => collapse I (A i)) z ↔
      ∃ x, member m A x ∧ collapse I x = z := by
  constructor
  · rintro ⟨w,hw,h⟩
    rw [← collapseWord ideal A w] at h
    cases e : value m A w with
    | none => rw [e] at h; contradiction
    | some a =>
      rw [e] at h
      exact ⟨a,⟨w,hw,e⟩,Option.some.inj h⟩
  · rintro ⟨x,⟨w,hw,e⟩,rfl⟩
    refine ⟨w,hw,?_⟩
    rw [← collapseWord ideal A w,e]
    rfl

-- Covers ordinary Rees multiplication by taking every P-entry to be some.
-- Includes both sandwich-zero cases and all positions of an absorbing zero.
theorem reesAssoc {G X Y : Type} (g : Gr G) (P : Y → X → Option G)
    (x y z : Option (X × G × Y)) :
    reesMul g P (reesMul g P x y) z = reesMul g P x (reesMul g P y z) := by
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      cases z with
      | none => rw [reesRightZero,reesRightZero,reesRightZero]
      | some z =>
        obtain ⟨i,a,j⟩ := x
        obtain ⟨k,b,l⟩ := y
        obtain ⟨u,c,v⟩ := z
        cases e : P j k <;> cases f : P l u <;> simp [reesMul,e,f,g.assoc]

end WG.Ideal













/- From a quotient's slow growth to small covers outside the collapsed set.
   This part does not assume either associativity or surjectivity. -/
namespace WG.Ideal
open WG.Statement WG.Descent

def bitIndex : List Bool → Nat
  | [] => 0
  | b::w => (if b then 1 else 0) + 2 * bitIndex w

theorem bitIndexBound (w : List Bool) : bitIndex w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.pow_succ,bitIndex]
    split <;> omega

theorem bitIndexInjective (u v : List Bool) (len : u.length = v.length)
    (e : bitIndex u = bitIndex v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons => simp at len
  | cons b u ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      rw [List.length_cons,List.length_cons] at len
      rw [bitIndex,bitIndex] at e
      have eq : b = c := by
        cases b <;> cases c <;> simp at e ⊢ <;> omega
      subst c
      have ht : bitIndex u = bitIndex v := by omega
      rw [ih v (by omega) ht]

-- The first k entries have distinct values and satisfy P.
def Packing {W V : Type} (P : W → Prop) (v : W → V) (k : Nat) : Prop :=
  ∃ f : Nat → W, (∀ i, i < k → P (f i)) ∧
    ∀ i j, i < k → j < k → v (f i) = v (f j) → i = j

theorem packingRestrict {W V : Type} {P : W → Prop} {v : W → V} {k n : Nat}
    (h : Packing P v k) (le : n ≤ k) : Packing P v n := by
  obtain ⟨f,hf,inj⟩ := h
  exact ⟨f,fun i hi => hf i (by omega),fun i j hi hj => inj i j (by omega) (by omega)⟩

theorem firstFailure (P : Nat → Prop) (base : P 0) (N : Nat) (bad : ¬ P N) :
    ∃ k : Nat, P k ∧ ¬ P (k+1) := by
  induction N with
  | zero => contradiction
  | succ N ih =>
    by_cases ok : P N
    · exact ⟨N,ok,bad⟩
    · exact ih ok

theorem packingCover {W V : Type} (x : W) (P : W → Prop) (v : W → V)
    (bound : ∃ N, ¬ Packing P v N) :
    ∃ l : List W, Packing P v l.length ∧ (∀ w, P w → v w ∈ l.map v) := by
  obtain ⟨N,bad⟩ := bound
  have base : Packing P v 0 :=
    ⟨fun _ => x,fun i hi => by omega,fun i j hi hj _ => by omega⟩
  obtain ⟨k,⟨f,hf,inj⟩,stop⟩ := firstFailure (Packing P v) base N bad
  refine ⟨(List.range k).map f,?_,?_⟩
  · rw [List.length_map,List.length_range]
    exact ⟨f,hf,inj⟩
  intro w hw
  by_cases old : ∃ i, i < k ∧ v (f i) = v w
  · obtain ⟨i,hi,e⟩ := old
    exact List.mem_map.mpr ⟨f i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,e⟩
  exfalso
  apply stop
  let u := fun i => if i = k then w else f i
  refine ⟨u,?_,?_⟩
  · intro i hi
    unfold u
    split
    · exact hw
    · exact hf i (by omega)
  · intro i j hi hj e
    unfold u at e
    by_cases a : i = k
    · by_cases b : j = k
      · omega
      · rw [ite_eq_left a,ite_eq_right b] at e
        exact False.elim (old ⟨j,by omega,e.symm⟩)
    · by_cases b : j = k
      · rw [ite_eq_right a,ite_eq_left b] at e
        exact False.elim (old ⟨i,by omega,e⟩)
      · rw [ite_eq_right a,ite_eq_right b] at e
        exact inj i j (by omega) (by omega) e

variable {M Q : Type} {s : Nat} {m : M → M → M} {q : Q → Q → Q}
  {A : Fin s → M} {I : M → Prop}

def OutsideWord (m : M → M → M) (A : Fin s → M) (I : M → Prop) (R : Nat)
    (w : List (Fin s)) : Prop :=
  w ≠ [] ∧ w.length ≤ R ∧ ∃ x, ¬ I x ∧ value m A w = some x

theorem noPacking (π : M → Q) (hom : ∀ x y, π (m x y) = q (π x) (π y))
    (separate : ∀ x y, ¬ I x → ¬ I y → π x = π y → x = y)
    {h n R : Nat} (small : Small q (fun i => π (A i)) h n) (le : R ≤ h*n) :
    ¬ Packing (OutsideWord m A I R) (value m A) (2^n) := by
  rintro ⟨f,hf,inj⟩
  have idx : ∀ w : List Bool, w.length = n → bitIndex w < 2^n := by
    intro w hw
    rw [← hw]
    exact bitIndexBound w
  apply small
  refine ⟨fun w => f (bitIndex w),?_,?_⟩
  · intro w hw
    have p := hf _ (idx _ hw)
    exact ⟨p.1,Nat.le_trans p.2.1 le⟩
  · intro u v hu hv eq
    have a := idx _ hu
    have b := idx _ hv
    obtain ⟨x,hx,ex⟩ := (hf _ a).2.2
    obtain ⟨y,hy,ey⟩ := (hf _ b).2.2
    rw [← valueMap π hom A,← valueMap π hom A,ex,ey] at eq
    have same : π x = π y := Option.some.inj eq
    have xy := separate x y hx hy same
    apply bitIndexInjective u v (hu.trans hv.symm)
    apply inj _ _ a b
    rw [ex,ey,xy]

theorem outsideCover (π : M → Q) (hom : ∀ x y, π (m x y) = q (π x) (π y))
    (separate : ∀ x y, ¬ I x → ¬ I y → π x = π y → x = y)
    (slow : Subexponential q (fun i => π (A i))) :
    Covered (fun n x => ¬ I x ∧ ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some x) := by
  let P := OutsideWord m A I
  have bounded : ∀ R, ∃ N, ¬ Packing (P R) (value m A) N := by
    intro R
    obtain ⟨N,b⟩ := slow 1 (by decide)
    exact ⟨2^(N+R),noPacking π hom separate (b (N+R) (by omega)) (by omega)⟩
  let witness := fun n => packingCover [] (P n) (value m A) (bounded n)
  let C := fun n => Classical.choose (witness n)
  have spec : ∀ n, Packing (P n) (value m A) (C n).length ∧
      (∀ w, P n w → value m A w ∈ (C n).map (value m A)) :=
    fun n => Classical.choose_spec (witness n)
  refine ⟨fun n => (C n).filterMap (value m A),?_,?_⟩
  · intro h hh
    obtain ⟨N,b⟩ := slow h hh
    refine ⟨N,?_⟩
    intro n hn R hr
    have short : (C R).length < 2^n := by
      by_cases big : 2^n ≤ (C R).length
      · exact False.elim (noPacking π hom separate (b n hn) hr (packingRestrict (spec R).1 big))
      · omega
    have size : ∀ l : List (List (Fin s)), (l.filterMap (value m A)).length ≤ l.length := by
      intro l
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        cases eq : value m A a <;> simp only [List.filterMap_cons,eq,List.length_cons] <;> omega
    exact Nat.lt_of_le_of_lt (size _) short
  · rintro k x ⟨hx,w,hw,le,e⟩ n hk
    have mem := (spec n).2 w ⟨hw,Nat.le_trans le hk,x,hx,e⟩
    rw [e] at mem
    exact List.mem_filterMap.mpr (List.mem_map.mp mem)

end WG.Ideal













/- The binary injection formulation is equivalent to an eventual bound
   on the exact cardinality of the nonempty word ball, for any product. -/
namespace WG.Ideal
open WG.Statement WG.Descent WG.Count

def ExactRate {M : Type} (m : M → M → M) {s : Nat} (A : Fin s → M) : Prop :=
  ∀ t : Nat, 0 < t → ∃ N, ∀ n : Nat, N ≤ n → ∃ l : List M,
    l.Nodup ∧ (∀ z, z ∈ l ↔ ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some z) ∧
    l.length * t^n ≤ (t+1)^n

-- The covering lists in Covered may have repetitions and extra elements.
theorem exactCut {M : Type} (P : M → Prop) (l : List M) :
    ∃ t : List M, t.Nodup ∧ t.length ≤ l.length ∧
      ∀ z, z ∈ t ↔ z ∈ l ∧ P z := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨t,nd,len,mem⟩ := ih
    by_cases fresh : P a ∧ a ∉ t
    · refine ⟨a::t,List.nodup_cons.mpr ⟨fresh.2,nd⟩,by simpa using len,?_⟩
      intro z
      rw [List.mem_cons,List.mem_cons,mem]
      constructor
      · rintro (rfl|⟨hz,hp⟩)
        · exact ⟨.inl rfl,fresh.1⟩
        · exact ⟨.inr hz,hp⟩
      · rintro ⟨e|hz,hp⟩
        · exact .inl e
        · exact .inr ⟨hz,hp⟩
    · refine ⟨t,nd,by rw [List.length_cons];omega,?_⟩
      intro z
      rw [List.mem_cons]
      constructor
      · intro hz
        obtain ⟨hl,hp⟩ := (mem z).mp hz
        exact ⟨.inr hl,hp⟩
      · rintro ⟨rfl|hz,hp⟩
        · exact Classical.byContradiction (fun no => fresh ⟨hp,no⟩)
        · exact (mem z).mpr ⟨hz,hp⟩

theorem exactRate_iff {M : Type} (m : M → M → M) {s : Nat} (A : Fin s → M) :
    ExactRate m A ↔ Subexponential m A := by
  constructor
  · intro exactRate h hh
    let t := 2^h * (1+1)
    have pos : 0 < t := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have gap : (t+1)^h < 2*t^h := by
      have e := closeRatio h 1 t (Nat.le_refl _)
      rw [Nat.one_mul] at e
      exact e
    obtain ⟨N,atRadius⟩ := exactRate t pos
    refine ⟨N+1,?_⟩
    intro n hn
    have enough : N ≤ h*n := by
      have step := Nat.mul_le_mul_right n hh
      rw [Nat.one_mul] at step
      omega
    obtain ⟨l,_,mem,bound⟩ := atRadius (h*n) enough
    have raised : ((t+1)^h)^n < (2*t^h)^n := Nat.pow_lt_pow_left gap (by omega)
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at raised
    have small := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound raised)
    apply small_cover m A h n (l.map some)
    · rw [List.length_map]
      exact small
    · intro w hw len
      cases ev : value m A w with
      | none =>
        cases w with
        | nil => contradiction
        | cons i u => rw [value] at ev; split at ev <;> contradiction
      | some z => exact List.mem_map.mpr ⟨z,(mem z).mpr ⟨w,hw,len,ev⟩,rfl⟩
  · intro slow
    have all := outsideCover (m := m) (q := m) (A := A) (I := fun _ => False)
      (fun x => x) (fun _ _ => rfl) (fun _ _ _ _ h => h) slow
    obtain ⟨C,light,cover⟩ := all
    intro t ht
    obtain ⟨N,bound⟩ := rateOfTiny light t ht
    refine ⟨N,?_⟩
    intro n hn
    let P := fun z => ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some z
    obtain ⟨l,nd,len,mem⟩ := exactCut P (C n)
    refine ⟨l,nd,?_,Nat.le_trans (Nat.mul_le_mul_right _ len) (bound n hn)⟩
    intro z
    rw [mem]
    exact ⟨fun h => h.2,fun hz => ⟨cover n z ⟨fun h => h,hz⟩ n (Nat.le_refl _),hz⟩⟩

end WG.Ideal







/- A scan from right to left. A pending prefix either avoids I or is
   empty. As soon as a new letter makes its value enter I we pay for
   the whole block and reset the pending prefix. No identity of M is
   needed. In this namespace an empty product is distinct from a zero
   of a Rees semigroup. -/
namespace WG.Ideal
open WG.Statement WG.Descent WG.Count

variable {M : Type} {s : Nat} {m : M → M → M} {A : Fin s → M} {I : M → Prop}
def link (m : M → M → M) : Option M → Option M → Option M
  | none, b => b
  | some a, none => some a
  | some a, some b => some (m a b)

def adjoin (m : M → M → M) (a : M) : Option M → M
  | none => a
  | some x => m a x

theorem adjoinVal (m : M → M → M) (A : Fin s → M) (i : Fin s) (w : List (Fin s)) :
    value m A (i::w) = some (adjoin m (A i) (value m A w)) := by
  rw [value]
  cases value m A w <;> rfl

theorem adjoinLink (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (a : M) (p t : Option M) :
    some (adjoin m a (link m p t)) = link m (some (adjoin m a p)) t := by
  cases p <;> cases t <;> simp only [link,adjoin,assoc]

def Outside (m : M → M → M) (A : Fin s → M) (I : M → Prop) (n : Nat) (x : M) :=
  ¬ I x ∧ ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some x

def Pending (m : M → M → M) (A : Fin s → M) (I : M → Prop) (n : Nat) : Option M → Prop
  | none => True
  | some x => Outside m A I n x

def Packet (m : M → M → M) (A : Fin s → M) (I : M → Prop) (n : Nat) (x : M) :=
  I x ∧ 0 < n ∧ ∃ (i : Fin s) (p : Option M), Pending m A I n p ∧ adjoin m (A i) p = x

def Finished (m : M → M → M) (B : Nat → M → Prop) (n : Nat) : Option M → Prop
  | none => True
  | some x => Chain m B n x

theorem pendingVal {w : List (Fin s)}
    (ok : ∀ x, value m A w = some x → ¬ I x) :
    Pending m A I (w.length+1) (value m A w) := by
  cases h : value m A w with
  | none => trivial
  | some x =>
    refine ⟨ok x h, w, ?_, Nat.le_succ _, h⟩
    intro e
    subst w
    contradiction

theorem finishPrepend {B : Nat → M → Prop} {i j : Nat} {x : M} {t : Option M}
    (hx : B i x) (ht : Finished m B j t) :
    ∃ k, k ≤ i+j ∧ Finished m B k (link m (some x) t) := by
  cases t with
  | none => exact ⟨i,by omega,Chain.one hx⟩
  | some y => exact ⟨i+j,Nat.le_refl _,Chain.more hx ht⟩

theorem scan (assoc : ∀ a b c, m (m a b) c = m a (m b c)) (A : Fin s → M)
    (I : M → Prop) (w : List (Fin s)) :
    ∃ (p : List (Fin s)) (j : Nat) (t : Option M),
      p.length + j ≤ w.length ∧
      (∀ x, value m A p = some x → ¬ I x) ∧
      Finished m (Packet m A I) j t ∧ value m A w = link m (value m A p) t := by
  induction w with
  | nil => exact ⟨[],0,none,by simp,by simp [value],True.intro,rfl⟩
  | cons i w ih =>
    obtain ⟨p,j,t,len,ok,ht,eq⟩ := ih
    let x := adjoin m (A i) (value m A p)
    have e : value m A (i::w) = link m (some x) t := by
      rw [adjoinVal,eq,adjoinLink assoc]
    by_cases hx : I x
    · have b : Packet m A I (p.length+1) x :=
        ⟨hx,Nat.succ_pos _,i,_,pendingVal ok,rfl⟩
      obtain ⟨k,le,fin⟩ := finishPrepend b ht
      refine ⟨[],k,_,?_,by simp [value],fin,e⟩
      simp only [List.length_nil,List.length_cons]
      omega
    · refine ⟨i::p,j,t,by simp only [List.length_cons]; omega,?_,ht,?_⟩
      · intro y he
        rw [adjoinVal] at he
        exact (Option.some.inj he : x = y) ▸ hx
      · rw [adjoinVal m A i p]
        exact e

theorem pendingCover (h : Covered (Outside m A I)) : Covered (Pending m A I) := by
  obtain ⟨C,hC,mem⟩ := h
  have light : Light (fun n => (C n).map some) := by
    unfold Light
    simp only [List.length_map]
    exact hC
  refine ⟨_,lightCons light none,?_⟩
  intro k x hx n le
  cases x with
  | none => exact List.mem_cons.mpr (.inl rfl)
  | some x => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x,mem _ _ hx n le,rfl⟩))

theorem packetCover (h : Covered (Outside m A I)) : Covered (Packet m A I) := by
  obtain ⟨C,hC,mem⟩ := pendingCover h
  have small : Light (fun _ => List.ofFn A) := tinyConst _
  refine ⟨_,lightPairs (adjoin m) small hC,?_⟩
  rintro k x ⟨_,_,i,p,hp,rfl⟩ n le
  exact pairMem (adjoin m) (List.mem_ofFn.mpr ⟨i,rfl⟩) (mem k p hp n le)

theorem finishedCover {B : Nat → M → Prop}
    (h : Covered (Chain m B)) : Covered (Finished m B) := by
  obtain ⟨C,hC,mem⟩ := h
  have light : Light (fun n => (C n).map some) := by
    unfold Light
    simp only [List.length_map]
    exact hC
  refine ⟨_,lightCons light none,?_⟩
  intro k x hx n le
  cases x with
  | none => exact List.mem_cons.mpr (.inl rfl)
  | some x => exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨x,mem _ _ hx n le,rfl⟩))

theorem scanSlow (assoc : ∀ a b c, m (m a b) c = m a (m b c))
    (small : Covered (Outside m A I))
    (chain : Covered (Chain m (Packet m A I))) : Subexponential m A := by
  obtain ⟨P,hP,pp⟩ := pendingCover small
  obtain ⟨T,hT,tt⟩ := finishedCover chain
  intro h hh
  obtain ⟨N,b⟩ := lightPairs (link m) hP hT h hh
  refine ⟨N,?_⟩
  intro n hn
  apply small_cover m A h n (pairs (link m) (P (h*n)) (T (h*n)))
  · exact b n hn _ (Nat.le_refl _)
  · intro w _ len
    obtain ⟨p,j,t,le,ok,ht,ev⟩ := scan assoc A I w
    have hp : Pending m A I p.length (value m A p) := by
      cases e : value m A p with
      | none => trivial
      | some x =>
        refine ⟨ok x e,p,?_,Nat.le_refl _,e⟩
        intro he
        subst p
        contradiction
    rw [ev]
    exact pairMem (link m) (pp _ _ hp _ (by omega)) (tt _ _ ht _ (by omega))
end WG.Ideal

namespace WG.Ideal
open WG.Statement WG.Descent WG.Count
variable {M X G Y : Type} {s : Nat} {m : M → M → M} {I : M → Prop}

-- The embedding is defined ONLY on the ideal, with no extension data.
-- P may have zero rows or columns. A missing entry is the zero of the
-- Rees semigroup. The word containing such a transition is still paid for.

end WG.Ideal


namespace WG.Ideal
open WG.Statement WG.Count


end WG.Ideal
















namespace WG.Ideal
open WG.Statement

-- At a single good radius, one extra slot suffices for the empty word.
theorem oneSmallList {M : Type} {s h n : Nat} {m : M → M → M} {A : Fin s → M}
    (sl : Small m A h n) :
    ∃ l : List (Option M), l.length ≤ 2^n ∧ ∀ w, List.length w ≤ h*n → value m A w ∈ l := by
  let P := OutsideWord m A (fun _ => False) (h*n)
  have bound : ¬ Packing P (value m A) (2^n) :=
    noPacking (m := m) (q := m) (A := A) (I := fun _ => False)
      (fun x => x) (fun _ _ => rfl) (fun _ _ _ _ e => e) sl (Nat.le_refl _)
  obtain ⟨C,packed,mem⟩ := packingCover [] P (value m A) ⟨2^n,bound⟩
  have short : C.length < 2^n := by
    by_cases big : 2^n ≤ C.length
    · exact False.elim (bound (packingRestrict packed big))
    · omega
  refine ⟨none :: C.map (value m A),?_,?_⟩
  · rw [List.length_cons,List.length_map]
    exact short
  · intro w hw
    apply List.mem_cons.mpr
    cases ev : value m A w with
    | none => exact .inl rfl
    | some x =>
      have ne : w ≠ [] := by
        intro e
        subst w
        contradiction
      have hit := mem w ⟨ne,hw,x,fun bad => bad,ev⟩
      rw [ev] at hit
      exact .inr hit

end WG.Ideal





namespace WG.Ideal
open WG.Statement WG.Descent

-- A word of length at most r*k splits into k pieces of length at most r,
-- allowing empty pieces. The symbol none represents the empty piece here.
theorem repeatCover {M : Type} {s r : Nat} {m : M → M → M} {A : Fin s → M}
    (assoc : ∀ x y z, m (m x y) z = m x (m y z)) (l : List (Option M))
    (mem : ∀ w : List (Fin s), w.length ≤ r → value m A w ∈ l) (k : Nat) :
    ∃ C : List (Option M), C.length = l.length ^ k ∧
      ∀ w : List (Fin s), w.length ≤ r*k → value m A w ∈ C := by
  have cat : ∀ u v : List (Fin s),
      value m A (u ++ v) = link m (value m A u) (value m A v) := by
    intro u v
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [List.cons_append,adjoinVal,adjoinVal,ih]
      exact adjoinLink assoc _ _ _
  induction k with
  | zero =>
    refine ⟨[none],by simp,?_⟩
    intro w hw
    have e : w = [] := List.length_eq_zero_iff.mp (by simpa using hw)
    rw [e]
    exact List.mem_cons.mpr (.inl rfl)
  | succ k ih =>
    obtain ⟨D,len,covered⟩ := ih
    refine ⟨pairs (link m) l D,?_,?_⟩
    · rw [pairSize,len,Nat.pow_succ,Nat.mul_comm]
    · intro w hw
      rw [Nat.mul_succ] at hw
      have first := mem (w.take r) (by rw [List.length_take];omega)
      have rest := covered (w.drop r) (by rw [List.length_drop];omega)
      have h := pairMem (link m) first rest
      rw [← cat,List.take_append_drop] at h
      exact h
end WG.Ideal



/- A strict rational cut form of the root condition: for each rational
   p/q > 1 all sufficiently late nth roots lie strictly below p/q.
   The test below only uses natural numbers. -/
namespace WG.Count

def RootCuts (u : Nat → Nat) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∃ N, ∀ n : Nat, N ≤ n → u n * q^n < p^n

theorem strictCut {p q n a : Nat} (hp : q < p) (hn : 0 < n)
    (h : a * (q+1)^n ≤ (q+2)^n) : a * q^n < p^n := by
  have gap : (q+2)*q < p*(q+1) := by
    have le := Nat.mul_le_mul_right (q+1) hp
    apply Nat.lt_of_lt_of_le _ le
    rw [Nat.mul_succ,Nat.succ_mul,Nat.succ_mul]
    omega
  have step := Nat.pow_lt_pow_left gap (Nat.ne_of_gt hn)
  rw [Nat.mul_pow,Nat.mul_pow] at step
  suffices hf : a * q^n * (q+1)^n < p^n * (q+1)^n from Nat.lt_of_mul_lt_mul_right hf
  calc
    _ = (a*(q+1)^n)*q^n := by ac_rfl
    _ ≤ (q+2)^n*q^n := Nat.mul_le_mul_right _ h
    _ < p^n*(q+1)^n := step

theorem rootCuts_iff (u : Nat → Nat) : RootCuts u ↔ Rate u := by
  constructor
  · intro h m hm
    obtain ⟨N,b⟩ := h (m+1) m hm (Nat.lt_succ_self _)
    exact ⟨N,fun n hn => Nat.le_of_lt (b n hn)⟩
  · intro h p q _ hq
    obtain ⟨N,b⟩ := h (q+1) (Nat.succ_pos _)
    exact ⟨N+1,fun n hn => strictCut hq (by omega) (b n (by omega))⟩

end WG.Count






namespace WG.Ideal
open WG.Statement
-- Equivalent formulations of the growth alternative.
theorem growthAlternative_iff_exact : GrowthAlternative.{0} ↔
    ∀ (K : Type) (F : FieldData K) (d s : Nat), 0 < d → 0 < s →
    ∀ A : Fin s → Mat K d, ExactRate (mm F) A ↔ NoFreePair (mm F) A := by
  constructor
  · intro h K F d s hd hs A
    exact (exactRate_iff _ _).trans (h K F d s hd hs A)
  · intro h K F d s hd hs A
    exact (exactRate_iff _ _).symm.trans (h K F d s hd hs A)
end WG.Ideal


/- The journal uses the negation of eventual exponential lower growth
   for ordinary semigroups. At every rational base > 1 and after every
   threshold there is a strict violation of that lower bound. This is
   weaker on arbitrary functions than requiring an eventual upper bound.
   Associativity and subdivision of words make them equivalent here. -/
namespace WG.Ideal
open WG.Statement WG.Descent WG.Count
variable {M : Type} {s : Nat} {m : M → M → M} {A : Fin s → M}

def NoExpLower (m : M → M → M) (A : Fin s → M) : Prop :=
  ∀ p q : Nat, 0 < q → q < p → ∀ N, ∃ n : Nat, N ≤ n ∧ ∃ l : List M,
    l.Nodup ∧ (∀ z, z ∈ l ↔ ∃ w, w ≠ [] ∧ w.length ≤ n ∧ value m A w = some z) ∧
    l.length * q^n < p^n

theorem goodRadius (h : NoExpLower m A) (d : Nat) (hd : 0 < d) :
    ∃ j : Nat, 0 < j ∧ Small m A d j := by
  let q := 2^(d*2) * (1+1)
  have pos : 0 < q := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  obtain ⟨R,hr,l,_,mem,b⟩ := h (q+1) q pos (Nat.lt_succ_self _) d
  let j := R / d
  have rem : R % d + d * j = R := Nat.mod_add_div R d
  have lt := Nat.mod_lt R hd
  have hj : 0 < j := by
    by_cases e : j = 0
    · rw [e,Nat.mul_zero] at rem
      omega
    · exact Nat.pos_of_ne_zero e
  have range : R ≤ d*2*j := by
    have e := Nat.mul_le_mul_left d hj
    rw [Nat.mul_one] at e
    rw [Nat.mul_right_comm,Nat.mul_two]
    omega
  have gap : (q+1)^(d*2) < 2*q^(d*2) := by
    have e := closeRatio (d*2) 1 q (Nat.le_refl _)
    rw [Nat.one_mul] at e
    exact e
  have up : ((q+1)^(d*2))^j < (2*q^(d*2))^j := Nat.pow_lt_pow_left gap (by omega)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at up
  have le := extendRatio (Nat.le_succ q) (Nat.le_of_lt b) range
  have short := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt le up)
  refine ⟨j,hj,?_⟩
  apply small_cover m A d j (l.map some)
  · rw [List.length_map]
    exact short
  · intro w hw len
    cases ev : value m A w with
    | none =>
      cases w with
      | nil => contradiction
      | cons i u => rw [value] at ev; split at ev <;> contradiction
    | some z => exact List.mem_map.mpr ⟨z,(mem z).mpr ⟨w,hw,by omega,ev⟩,rfl⟩

theorem eventualFromOne (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    {d j : Nat} (hj : 0 < j) (sl : Small m A (d*2) j) :
    ∀ n : Nat, 2*j+1 ≤ n → Small m A d n := by
  obtain ⟨l,size,mem⟩ := oneSmallList sl
  intro n hn
  let u := n / (2*j)
  let k := u+1
  have rem : n % (2*j) + (2*j)*u = n := Nat.mod_add_div n (2*j)
  have lt := Nat.mod_lt n (by omega : 0 < 2*j)
  have range : d*n ≤ d*2*j*k := by
    rw [Nat.mul_assoc d 2 j,Nat.mul_assoc d]
    apply Nat.mul_le_mul_left
    unfold k
    rw [Nat.mul_succ]
    omega
  have cost : j*k < n := by
    rw [Nat.mul_assoc 2 j u] at rem
    unfold k
    rw [Nat.mul_succ]
    omega
  obtain ⟨C,len,cover⟩ := repeatCover assoc l mem k
  apply small_cover m A d n C
  · rw [len]
    have b : l.length ^ k ≤ (2^j)^k := Nat.pow_le_pow_left size k
    rw [← Nat.pow_mul] at b
    exact Nat.lt_of_le_of_lt b (Nat.pow_lt_pow_right (by decide) cost)
  · exact fun w _ hw => cover w (Nat.le_trans hw range)

theorem noExpLower_iff (assoc : ∀ x y z, m (m x y) z = m x (m y z)) :
    NoExpLower m A ↔ ExactRate m A := by
  constructor
  · intro h
    apply (exactRate_iff _ _).mpr
    intro d hd
    obtain ⟨j,hj,sl⟩ := goodRadius h (d*2) (by omega)
    exact ⟨2*j+1,eventualFromOne assoc hj sl⟩
  · intro h p q _ hp N
    obtain ⟨K,t⟩ := h (q+1) (Nat.succ_pos _)
    obtain ⟨l,nd,mem,le⟩ := t (K+N+1) (by omega)
    exact ⟨K+N+1,by omega,l,nd,mem,strictCut hp (by omega) le⟩


end WG.Ideal
namespace WG.MathBridge
open WG.Count
open scoped commutatorElement

def standardGr (G : Type) [Group G] : Gr G where
  e := 1
  m := (· * ·)
  inv := Inv.inv
  assoc := mul_assoc
  left := one_mul
  right := mul_one
  rinv := mul_inv_cancel
  linv := inv_mul_cancel

variable {G : Type} [Group G]

theorem br_standard (a b : G) : (standardGr G).br a b = ⁅a,b⁆ := by
  change a * b * (b * a)⁻¹ = _
  rw [commutatorElement_def,mul_inv_rev,mul_assoc (a * b)]

theorem lower_iff (n : ℕ) (x : G) :
    lower (standardGr G) n x ↔ x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n generalizing x with
  | zero => simp only [lower,Subgroup.lowerCentralSeries_zero,Subgroup.mem_top]
  | succ n ih =>
    rw [lower,Subgroup.lowerCentralSeries_succ]
    constructor
    · intro hx
      induction hx with
      | one => exact Subgroup.one_mem _
      | of_mem h =>
        obtain ⟨a,b,ha,rfl⟩ := h
        rw [br_standard]
        exact Subgroup.commutator_mem_commutator ((ih a).mp ha) (Subgroup.mem_top b)
      | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb
      | inv _ ha => exact Subgroup.inv_mem _ ha
    · let P := fun t => ∃ a b, lower (standardGr G) n a ∧ (standardGr G).br a b = t
      let S : Subgroup G := {
        carrier := {x | Generated (standardGr G) P x}
        one_mem' := Generated.one
        mul_mem' := fun h k => Generated.mul h k
        inv_mem' := fun h => Generated.inv h }
      have le : ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ ≤ S := by
        apply Subgroup.commutator_le.mpr
        intro a ha b _
        exact Generated.of_mem (g := standardGr G) (P := P)
          ⟨a,b,(ih a).mpr ha,br_standard a b⟩
      exact fun h => le h

theorem nilpotent_iff (G : Type) [Group G] :
    WG.Count.Nilpotent (standardGr G) ↔ Group.IsNilpotent G := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,le_bot_iff.mp (fun x hx => Subgroup.mem_bot.mpr (h x ((lower_iff n x).mpr hx)))⟩
  · rintro ⟨n,eq⟩
    refine ⟨n,?_⟩
    intro x hx
    have h := (lower_iff n x).mp hx
    rw [eq] at h
    exact Subgroup.mem_bot.mp h

end WG.MathBridge





namespace WG.MathBridge
open WG.Count

@[instance_reducible] def asGroup {G : Type} (g : Gr G) : Group G where
  one := g.e
  mul := g.m
  inv := g.inv
  mul_assoc := g.assoc
  one_mul := g.left
  mul_one := g.right
  inv_mul_cancel := g.linv

-- WG uses right cosets H*r, while the quotient in Mathlib uses left
-- cosets. Inversion exchanges them without any normality assumption.
theorem right_cover_iff {G : Type} [Group G] (S : Subgroup G) :
    S.FiniteIndex ↔ ∃ l : List G, ∀ x : G, ∃ r ∈ l, x * r⁻¹ ∈ S := by
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  constructor
  · intro finite
    let _ : Finite (G ⧸ S) := finite
    obtain ⟨l,_,all⟩ := Finite.exists_univ_list (G ⧸ S)
    have onto : Function.Surjective (QuotientGroup.mk : G → G ⧸ S) :=
      QuotientGroup.mk_surjective
    let rep := Function.surjInv onto
    refine ⟨l.map (fun z => (rep z)⁻¹),?_⟩
    intro x
    let q := (QuotientGroup.mk x⁻¹ : G ⧸ S)
    refine ⟨(rep q)⁻¹,List.mem_map.mpr ⟨q,all q,rfl⟩,?_⟩
    have e : (QuotientGroup.mk x⁻¹ : G ⧸ S) = QuotientGroup.mk (rep q) :=
      (Function.surjInv_eq onto q).symm
    have h := QuotientGroup.eq.mp e
    rw [inv_inv] at h
    rw [inv_inv]
    exact h
  · rintro ⟨l,h⟩
    let _ : Finite {x // x ∈ l} := Set.finite_coe_iff.mpr (List.finite_toSet l)
    apply Finite.of_surjective (fun r : {x // x ∈ l} => (QuotientGroup.mk r.val⁻¹ : G ⧸ S))
    intro q
    obtain ⟨z,rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨r,hr,mem⟩ := h z⁻¹
    exact ⟨⟨r,hr⟩,(QuotientGroup.eq.mpr mem).symm⟩

theorem virtually_iff (G : Type) [Group G] :
    WG.Count.VirtuallyNilpotent (standardGr G) ↔ Group.IsVirtuallyNilpotent G := by
  constructor
  · rintro ⟨H,h,nilp,⟨D⟩⟩
    let _ : Group H := asGroup h
    let _ : Group.IsNilpotent H := (nilpotent_iff H).mp nilp
    let f : H →* G := {
      toFun := D.incl
      map_one' := D.one
      map_mul' := D.mul }
    refine ⟨f.range,Group.nilpotent_of_surjective f.rangeRestrict
      f.rangeRestrict_surjective,(right_cover_iff _).mpr ⟨D.reps,?_⟩⟩
    intro x
    obtain ⟨a,r,hr,e⟩ := D.cover x
    refine ⟨r,hr,MonoidHom.mem_range.mpr ⟨a,?_⟩⟩
    change f a * r = x at e
    rw [← e,mul_inv_cancel_right]
  · rintro ⟨S,nilp,idx⟩
    obtain ⟨l,h⟩ := (right_cover_iff S).mp idx
    refine ⟨S,standardGr S,(nilpotent_iff S).mpr nilp,⟨{
      incl := Subtype.val
      one := rfl
      mul := fun _ _ => rfl
      inj := fun _ _ => Subtype.ext
      reps := l
      cover := ?_ }⟩⟩
    intro x
    obtain ⟨r,hr,m⟩ := h x
    exact ⟨⟨x * r⁻¹,m⟩,r,hr,inv_mul_cancel_right x r⟩

theorem rawNilpotent_iff {G : Type} (g : Gr G) :
    WG.Count.Nilpotent g ↔ @Group.IsNilpotent G (asGroup g) :=
  @nilpotent_iff G (asGroup g)

theorem rawVirtually_iff {G : Type} (g : Gr G) :
    WG.Count.VirtuallyNilpotent g ↔ @Group.IsVirtuallyNilpotent G (asGroup g) :=
  @virtually_iff G (asGroup g)

theorem generated_iff {G : Type} [Group G] (P : G → Prop) (x : G) :
    Generated (standardGr G) P x ↔ x ∈ Subgroup.closure {a | P a} := by
  constructor
  · intro h
    induction h with
    | one => exact Subgroup.one_mem _
    | of_mem h => exact Subgroup.subset_closure h
    | mul _ _ ha hb => exact Subgroup.mul_mem _ ha hb
    | inv _ ha => exact Subgroup.inv_mem _ ha
  · let S : Subgroup G := {
      carrier := {z | Generated (standardGr G) P z}
      one_mem' := Generated.one
      mul_mem' := fun h k => Generated.mul h k
      inv_mem' := fun h => Generated.inv h }
    have le : Subgroup.closure {a | P a} ≤ S :=
      (Subgroup.closure_le S).mpr (fun _ h => Generated.of_mem (g := standardGr G) (P := P) h)
    exact fun h => le h

end WG.MathBridge







namespace WG.MathBridge
open Filter
open scoped ENNReal

-- A positive integer denominator lets the natural-number inequality
-- be transported into the reals exactly.
theorem castRate_iff (a m n : ℕ) (hm : 0 < m) :
    a * m^n ≤ (m+1)^n ↔ (a : ℝ) ≤ (1 + 1 / (m : ℝ))^n := by
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have eq : (1 + 1 / (m : ℝ)) = ((m : ℝ) + 1) / m := by
    rw [add_div,div_self mp.ne']
  rw [eq,div_pow,le_div_iff₀ (pow_pos mp n),← Nat.cast_le (α := ℝ)]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

theorem realRate_iff (u : Nat → Nat) :
    WG.Count.Rate u ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (u n : ℝ) < (1 + ε)^n := by
  constructor
  · intro h ε he
    obtain ⟨m,lt⟩ := exists_nat_one_div_lt he
    have hm : 0 < m+1 := Nat.succ_pos _
    have mp : 0 < ((m+1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
    have gap : 1 + 1 / ((m+1 : ℕ) : ℝ) < 1 + ε := by
      rw [Nat.cast_add,Nat.cast_one]
      exact add_lt_add_right lt _
    obtain ⟨N,bound⟩ := h (m+1) hm
    refine eventually_atTop.mpr ⟨max N 1,?_⟩
    intro n hn
    have v := (castRate_iff (u n) (m+1) n hm).mp (bound n ((le_max_left _ _).trans hn))
    exact v.trans_lt (pow_lt_pow_left₀ gap
      (add_nonneg zero_le_one (one_div_pos.mpr mp).le)
      (Nat.ne_of_gt ((le_max_right _ _).trans hn)))
  · intro h m hm
    have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨N,v⟩ := eventually_atTop.mp (h _ (one_div_pos.mpr mp))
    exact ⟨N,fun n hn => (castRate_iff (u n) m n hm).mpr (v n hn).le⟩

theorem root_lt_iff (a n : ℕ) (hn : 0 < n) (b : ℝ) (hb : 0 < b) :
    (a : ℝ≥0∞) ^ ((n : ℝ)⁻¹) < ENNReal.ofReal b ↔ (a : ℝ) < b^n := by
  rw [ENNReal.rpow_inv_lt_iff (Nat.cast_pos.mpr hn),ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow hb.le,← ENNReal.ofReal_natCast,ENNReal.ofReal_lt_ofReal_iff (pow_pos hb n)]

-- Use the complete order on the extended nonnegative reals. This
-- statement does not assume that the roots are bounded or that u is
-- nondecreasing. Restrict to n ≥ 1 only after passing to the filter.
theorem limsupRate_iff (u : Nat → Nat) :
    WG.Count.Rate u ↔
      limsup (fun n : ℕ => (u n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop ≤ 1 := by
  rw [realRate_iff,Filter.limsup_le_iff]
  constructor
  · intro h y hy
    have cut : ∃ b : ℝ, 1 < b ∧ ENNReal.ofReal b ≤ y := by
      by_cases top : y = ∞
      · exact ⟨1+1,lt_add_of_pos_right _ zero_lt_one,top.symm ▸ le_top⟩
      · have h' := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top top).mpr hy
        rw [ENNReal.toReal_one] at h'
        exact ⟨y.toReal,h',(ENNReal.ofReal_toReal top).le⟩
    obtain ⟨b,hb,le⟩ := cut
    have v := h (b-1) (sub_pos.mpr hb)
    rw [add_sub_cancel] at v
    refine (v.and (eventually_ge_atTop 1)).mono ?_
    intro n hn
    exact ((root_lt_iff (u n) n hn.2 b (zero_lt_one.trans hb)).mpr hn.1).trans_le le
  · intro h ε he
    have lt : (1 : ℝ) < 1 + ε := lt_add_of_pos_right _ he
    have positive := zero_lt_one.trans lt
    have up : (1 : ℝ≥0∞) < ENNReal.ofReal (1 + ε) := by
      rw [← ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff positive]
      exact lt
    refine ((h _ up).and (eventually_ge_atTop 1)).mono ?_
    intro n hn
    exact (root_lt_iff (u n) n hn.2 (1+ε) positive).mp hn.1

end WG.MathBridge







namespace WG.MathBridge
open WG.Count Filter
open scoped ENNReal

variable {G : Type} [Group G]

-- Cost i+1 contributes exactly b (i+1) labels. Labels may have
-- coincident images in G. The ball counts products, not words.
def wordBall (b : ℕ → ℕ) (f : Label b → G) (n : ℕ) : Set G :=
  {z | ∃ w : List (Label b), w ≠ [] ∧ (w.map (weight b)).sum ≤ n ∧ (w.map f).prod = z}

end WG.MathBridge
namespace WG.MathBridge
open WG.Statement Filter
open scoped ENNReal

variable {M : Type} (m : M → M → M) {s : Nat} (A : Fin s → M)

def ordBall (n : ℕ) : Set M :=
  {z | ∃ w : List (Fin s), w ≠ [] ∧ w.length ≤ n ∧ value m A w = some z}

-- A finite alphabet suffices for finiteness, even before imposing
-- associativity or a growth bound. The radius-zero ball is empty.
theorem ordBall_list (n : ℕ) :
    ∃ l : List M, l.Nodup ∧ ∀ z, z ∈ l ↔ z ∈ ordBall m A n := by
  have words : ∀ k : ℕ, ∃ l : List (List (Fin s)), ∀ w, w.length ≤ k → w ∈ l := by
    intro k
    induction k with
    | zero =>
      refine ⟨[[]],?_⟩
      intro w hw
      have e : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      exact List.mem_cons.mpr (.inl e)
    | succ k ih =>
      obtain ⟨l,hit⟩ := ih
      refine ⟨[] :: (List.finRange s).flatMap (fun i => l.map (List.cons i)),?_⟩
      intro w hw
      cases w with
      | nil => exact List.mem_cons.mpr (.inl rfl)
      | cons i w =>
        have le : w.length ≤ k := Nat.le_of_succ_le_succ hw
        exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
          ⟨i,by simp,List.mem_map.mpr ⟨w,hit w le,rfl⟩⟩))
  obtain ⟨l,hit⟩ := words n
  obtain ⟨u,nd,_,mem⟩ := WG.Ideal.exactCut (fun z => z ∈ ordBall m A n)
    (l.filterMap (value m A))
  refine ⟨u,nd,?_⟩
  intro z
  rw [mem]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  obtain ⟨w,_,len,ev⟩ := h
  exact List.mem_filterMap.mpr ⟨w,hit w len,ev⟩

theorem ordBall_finite (n : ℕ) : (ordBall m A n).Finite := by
  obtain ⟨l,_,mem⟩ := ordBall_list m A n
  exact (List.finite_toSet l).subset (fun z hz => (mem z).mpr hz)

theorem ordBall_ncard (n : ℕ) (l : List M) (nd : l.Nodup)
    (mem : ∀ z, z ∈ l ↔ z ∈ ordBall m A n) : (ordBall m A n).ncard = l.length := by
  classical
  have eq : ordBall m A n = (l.toFinset : Set M) := by
    apply Set.ext
    intro z
    rw [Finset.mem_coe,List.mem_toFinset,mem]
  rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]

theorem ordinary_limsup_iff :
    Subexponential m A ↔
      limsup (fun n : ℕ => ((ordBall m A n).ncard : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop ≤ 1 := by
  rw [← WG.Ideal.exactRate_iff,← limsupRate_iff (fun n => (ordBall m A n).ncard)]
  constructor
  · intro h t ht
    obtain ⟨N,ev⟩ := h t ht
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨l,nd,mem,le⟩ := ev n hn
    change (ordBall m A n).ncard * t^n ≤ (t+1)^n
    rw [ordBall_ncard m A n l nd mem]
    exact le
  · intro h t ht
    obtain ⟨N,ev⟩ := h t ht
    refine ⟨N,?_⟩
    intro n hn
    obtain ⟨l,nd,mem⟩ := ordBall_list m A n
    refine ⟨l,nd,mem,?_⟩
    rw [← ordBall_ncard m A n l nd mem]
    exact ev n hn

end WG.MathBridge
namespace WG.Journal
open WG.MathBridge Filter
open scoped ENNReal

/-- Growth convention on p. 671 of the journal version. -/
def Weak (u : ℕ → ℕ) : Prop := ¬ ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c^n ≤ (u n : ℝ)

def Roots (u : ℕ → ℕ) : Prop :=
  limsup (fun n : ℕ => (u n : ℝ≥0∞) ^ ((n : ℝ)⁻¹)) atTop ≤ 1

theorem roots_weak {u : ℕ → ℕ} (h : Roots u) : Weak u := by
  rintro ⟨c,hc,e⟩
  have b := (realRate_iff u).mp ((limsupRate_iff u).mpr ‹Roots u›) (c-1) (by linarith)
  rw [add_sub_cancel] at b
  exact (b.and e).exists.elim fun _ g => (not_lt_of_ge g.2) g.1

theorem rational_grid (u : ℕ → ℕ) :
    Weak u ↔ ∀ p q : ℕ, 0 < q → q < p → ∀ N : ℕ, ∃ n ≥ N, u n * q^n < p^n := by
  have cast (p q n : ℕ) (hq : 0 < q) :
      u n * q^n < p^n ↔ (u n : ℝ) < ((p : ℝ) / q)^n := by
    have h : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    rw [div_pow,lt_div_iff₀ (pow_pos h _),← Nat.cast_lt (α := ℝ)]
    simp only [Nat.cast_mul,Nat.cast_pow]
  constructor
  · intro h p q hq hp N
    by_contra bad
    have bad : ∀ n ≥ N, p^n ≤ u n * q^n := fun n hn => le_of_not_gt (fun k => bad ⟨n,hn,k⟩)
    refine h ⟨(p : ℝ)/q, (one_lt_div (Nat.cast_pos.mpr hq)).mpr (Nat.cast_lt.mpr hp), ?_⟩
    exact eventually_atTop.mpr ⟨N,fun n hn => le_of_not_gt
      (fun hlt => (not_lt_of_ge (bad n hn)) ((cast p q n hq).mpr hlt))⟩
  · rintro h ⟨c,hc,he⟩
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show (0:ℝ) < c-1 by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp he
    obtain ⟨n,hn,lt⟩ := h (m+1+1) (m+1) (by omega) (by omega) N
    have hp : (0:ℝ) < ((m+1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have step : (((m+1+1 : ℕ):ℝ) / (m+1:ℕ)) < c := by
      rw [Nat.cast_add (m+1) 1,Nat.cast_one,add_div,div_self hp.ne',Nat.cast_add,Nat.cast_one]
      linarith
    have small := (cast _ _ n (Nat.succ_pos m)).mp lt
    have le := pow_le_pow_left₀ (by positivity) step.le n
    exact (not_lt_of_ge (le.trans (hN n hn))) small

theorem weak_iff {M : Type} {s : ℕ} (m : M → M → M) (A : Fin s → M) :
    Weak (fun n => (ordBall m A n).ncard) ↔ WG.Ideal.NoExpLower m A := by
  rw [rational_grid]
  constructor
  · intro h p q hq hp N
    obtain ⟨n,hn,t⟩ := h p q hq hp N
    obtain ⟨l,nd,e⟩ := ordBall_list m A n
    rw [ordBall_ncard m A n l nd e] at t
    exact ⟨n,hn,l,nd,e,t⟩
  · intro h p q hq hp N
    obtain ⟨n,hn,l,nd,e,t⟩ := h p q hq hp N
    exact ⟨n,hn,by rw [ordBall_ncard m A n l nd e]; exact t⟩

theorem weak_roots_semigroup {M : Type} {s : ℕ} (m : M → M → M) (A : Fin s → M)
    (assoc : ∀ a b c, m (m a b) c = m a (m b c)) :
    Weak (fun n => (ordBall m A n).ncard) ↔ Roots (fun n => (ordBall m A n).ncard) := by
  rw [weak_iff,WG.Ideal.noExpLower_iff assoc,WG.Ideal.exactRate_iff]
  exact ordinary_limsup_iff m A

end WG.Journal


namespace WG.Journal
open WG.MathBridge WG.Statement
variable {M : Type} [Semigroup M] {s : ℕ}

/-- A word has a first letter, and no identity is adjoined. -/
def positiveBall (A : Fin s → M) (n : ℕ) : Set M :=
  {z | ∃ i : Fin s, ∃ w : List (Fin s), w.length < n ∧
    w.foldl (fun u j => u * A j) (A i) = z}

theorem fold_prefix (A : Fin s → M) (w : List (Fin s)) (a b : M) :
    w.foldl (fun u j => u * A j) (a*b) = a * w.foldl (fun u j => u * A j) b := by
  induction w generalizing b with
  | nil => rfl
  | cons j w ih => rw [List.foldl_cons,List.foldl_cons,mul_assoc,ih]

theorem read_positive (A : Fin s → M) (i : Fin s) (w : List (Fin s)) :
    value (· * ·) A (i::w) = some (w.foldl (fun u j => u * A j) (A i)) := by
  induction w generalizing i with
  | nil => rfl
  | cons j w ih => rw [value,ih,List.foldl_cons,fold_prefix]

theorem positiveBall_eq (A : Fin s → M) (n : ℕ) :
    positiveBall A n = ordBall (· * ·) A n := by
  ext z
  constructor
  · rintro ⟨i,w,hw,rfl⟩
    exact ⟨i::w,List.cons_ne_nil _ _,hw,read_positive _ _ _⟩
  · rintro ⟨_|⟨i,w⟩,h,hw,e⟩
    · contradiction
    · rw [read_positive] at e
      exact ⟨i,w,hw,Option.some.inj e⟩

theorem positiveBall_finite (A : Fin s → M) (n : ℕ) : (positiveBall A n).Finite := by
  rw [positiveBall_eq]
  exact ordBall_finite _ _ _

structure TwoSided (M : Type) [Semigroup M] where
  carrier : Set M
  absorb : ∀ x y, x ∈ carrier ∨ y ∈ carrier → x*y ∈ carrier

variable (I : TwoSided M)

abbrev memberI (x : M) := x ∈ I.carrier
noncomputable def reesRel : Setoid M := Setoid.ker (WG.Ideal.collapse (memberI I))
def ReesQuot := Quotient (reesRel I)
noncomputable def project (a : M) : ReesQuot I := Quotient.mk (reesRel I) a

theorem class_eq (a b : M) :
    project I a = project I b ↔ a = b ∨ (a ∈ I.carrier ∧ b ∈ I.carrier) :=
  Iff.trans (show project I a = project I b ↔
    WG.Ideal.collapse (memberI I) a = WG.Ideal.collapse (memberI I) b from
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩) (WG.Ideal.collapseEq a b)

theorem project_surjective : Function.Surjective (project I) := by
  intro x
  exact Quotient.inductionOn x (fun a => ⟨a,rfl⟩)

noncomputable def reesView : ReesQuot I → Option M :=
  Quotient.lift (WG.Ideal.collapse (memberI I)) (fun _ _ h => h)

theorem reesView_injective : Function.Injective (reesView I) := by
  intro x y
  obtain ⟨a,rfl⟩ := project_surjective I x
  obtain ⟨b,rfl⟩ := project_surjective I y
  exact fun h => Quotient.sound h

noncomputable def reesProduct : ReesQuot I → ReesQuot I → ReesQuot I :=
  Quotient.lift₂ (s₁ := reesRel I) (s₂ := reesRel I) (fun a b => project I (a*b)) (by
    intro a b c d h k
    apply Quotient.sound
    change WG.Ideal.collapse (memberI I) (a*b) = WG.Ideal.collapse (memberI I) (c*d)
    change WG.Ideal.collapse (memberI I) a = WG.Ideal.collapse (memberI I) c at h
    change WG.Ideal.collapse (memberI I) b = WG.Ideal.collapse (memberI I) d at k
    rw [WG.Ideal.collapseHom (m := (· * ·)) (I := memberI I) I.absorb,
        WG.Ideal.collapseHom (m := (· * ·)) (I := memberI I) I.absorb,h,k])

@[instance_reducible] noncomputable def reesSemigroup : Semigroup (ReesQuot I) where
  mul := reesProduct I
  mul_assoc := by
    intro x y z
    obtain ⟨a,rfl⟩ := project_surjective I x
    obtain ⟨b,rfl⟩ := project_surjective I y
    obtain ⟨c,rfl⟩ := project_surjective I z
    exact congrArg (project I) (mul_assoc a b c)

attribute [local instance] reesSemigroup

theorem project_mul (a b : M) : project I (a*b) = project I a * project I b := rfl

theorem reesView_mul (x y : ReesQuot I) :
    reesView I (x*y) = WG.Ideal.quotMul (· * ·) (memberI I) (reesView I x) (reesView I y) := by
  obtain ⟨a,rfl⟩ := project_surjective I x
  obtain ⟨b,rfl⟩ := project_surjective I y
  exact WG.Ideal.collapseHom (m := (· * ·)) (I := memberI I) I.absorb a b

theorem view_word (A : Fin s → M) (w : List (Fin s)) :
    (value (· * ·) (project I ∘ A) w).map (reesView I) =
      value (WG.Ideal.quotMul (· * ·) (memberI I)) (fun i => WG.Ideal.collapse (memberI I) (A i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [value,value,← ih]
    cases e : value (· * ·) (project I ∘ A) w with
    | none => rfl
    | some z => exact congrArg some (reesView_mul I (project I (A i)) z)

theorem quotient_ball_view (A : Fin s → M) (n : ℕ) :
    reesView I '' positiveBall (project I ∘ A) n =
      ordBall (WG.Ideal.quotMul (· * ·) (memberI I)) (fun i => WG.Ideal.collapse (memberI I) (A i)) n := by
  rw [positiveBall_eq]
  ext z
  constructor
  · rintro ⟨q,⟨w,ne,le,v⟩,rfl⟩
    refine ⟨w,ne,le,?_⟩
    rw [← view_word,v]
    rfl
  · rintro ⟨w,ne,le,v⟩
    rw [← view_word] at v
    cases e : value (· * ·) (project I ∘ A) w with
    | none => rw [e] at v; contradiction
    | some q =>
      rw [e] at v
      exact ⟨q,⟨w,ne,le,e⟩,Option.some.inj v⟩

theorem quotient_ball_size (A : Fin s → M) (n : ℕ) :
    (positiveBall (project I ∘ A) n).ncard =
      (ordBall (WG.Ideal.quotMul (· * ·) (memberI I)) (fun i => WG.Ideal.collapse (memberI I) (A i)) n).ncard := by
  rw [← quotient_ball_view,Set.ncard_image_of_injective _ (reesView_injective I)]

variable {X G Y : Type} [Group G]

def sandwich (P : Y → X → Option G) :
    Option (X × G × Y) → Option (X × G × Y) → Option (X × G × Y)
  | some (i,a,j), some (k,b,l) => (P j k).map (fun u => (i,a*u*b,l))
  | _,_ => none

theorem sandwich_eq (P : Y → X → Option G) (a b : Option (X × G × Y)) :
    sandwich P a b = WG.Ideal.reesMul (standardGr G) P a b := by
  rcases a with _|⟨i,u,j⟩
  · cases b <;> rfl
  rcases b with _|⟨k,v,l⟩
  · rfl
  cases h : P j k with
  | none => simp [sandwich,WG.Ideal.reesMul,h]
  | some c => simp [sandwich,WG.Ideal.reesMul,standardGr,h,mul_assoc]

/-- Journal Conjecture 4.5. Quotient balls use the true quotient.
The same assertion applies to any finite tuple in the ambient semigroup,
so no generation hypothesis about elements outside its range is needed. -/
def IdealClaim : Prop :=
  ∀ {M X G Y : Type} [Semigroup M] [Group G] {s : ℕ}
    (A : Fin s → M) (I : TwoSided M), Group.IsVirtuallyNilpotent G →
    ∀ (P : Y → X → Option G) (f : I.carrier → Option (X × G × Y)),
      Function.Injective f →
      (∀ a b : I.carrier, f ⟨a.val*b.val,I.absorb _ _ (.inl a.property)⟩ = sandwich P (f a) (f b)) →
      Weak (fun n => (positiveBall (project I ∘ A) n).ncard) →
      Weak (fun n => (positiveBall A n).ncard)


open WG.Count
def legal (b : ℕ → ℕ) (a : ℕ × ℕ) := 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.2 ≤ b a.1

def products (b : ℕ → ℕ) (g : ℕ → ℕ → G) (n : ℕ) : Set G :=
  {z | ∃ w : List (ℕ × ℕ), w ≠ [] ∧ (∀ a ∈ w, legal b a) ∧
    (w.map Prod.fst).sum ≤ n ∧ (w.map fun a => g a.1 a.2).prod = z}

def indices {b : ℕ → ℕ} (a : Label b) : ℕ × ℕ := (a.1+1,a.2.val+1)

theorem lift_labels (b : ℕ → ℕ) (w : List (ℕ × ℕ)) :
    (∀ a ∈ w, legal b a) ↔ ∃ v : List (Label b), v.map indices = w := by
  constructor
  · intro h
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons a w ih =>
      obtain ⟨i,j⟩ := a
      obtain ⟨hi,hj,hl⟩ := h (i,j) (by simp)
      change 1 ≤ i at hi
      change 1 ≤ j at hj
      change j ≤ b i at hl
      obtain ⟨v,rfl⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      have e : i-1+1 = i := by omega
      exact ⟨⟨i-1,⟨j-1,by rw [e]; omega⟩⟩::v, by simp [indices,e,show j-1+1 = j by omega]⟩
  · rintro ⟨v,rfl⟩ a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨Nat.succ_pos _,Nat.succ_pos _,t.2.isLt⟩

theorem products_eq (b : ℕ → ℕ) (g : ℕ → ℕ → G) (n : ℕ) :
    products b g n = wordBall b (fun a => g (a.1+1) (a.2.val+1)) n := by
  ext z
  constructor
  · rintro ⟨w,ne,h,l,e⟩
    obtain ⟨v,rfl⟩ := (lift_labels b w).mp h
    rw [List.map_map] at l e
    exact ⟨v,fun q => ne (by simp [q]),l,e⟩
  · rintro ⟨v,ne,l,e⟩
    refine ⟨v.map indices, by simpa using ne, (lift_labels b _).mpr ⟨v,rfl⟩,?_,?_⟩
    · rw [List.map_map]; exact l
    · rw [List.map_map]; exact e

def SequenceClaim : Prop :=
  ∀ {G : Type} [Group G], Group.IsNilpotent G →
    ∀ b : ℕ → ℕ, (∀ i : ℕ, 1 ≤ i → 0 < b i) → ∀ g : ℕ → ℕ → G,
      Roots (fun n => ∑ i ∈ Finset.range n, b (i+1)) →
        (∀ n, (products b g n).Finite) ∧ Roots (fun n => (products b g n).ncard)


end WG.Journal

namespace WG.Route52
open WG.Count WG.MathBridge WG.Journal WG.Descent

/-- Taking prefix sums preserves the root condition. No monotonicity of the
input is needed. -/
theorem prefix_sums {b : ℕ → ℕ} (h : Tiny b) :
    Roots (fun n => ∑ i ∈ Finset.range n, b (i+1)) := by
  let m := fun n : ℕ => (Finset.range n).sup (fun i => b (i+1))
  have sm : Tiny m := by
    intro k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨N,?_⟩
    intro n hn R hR
    refine (Finset.sup_lt_iff (show (⊥ : ℕ) < 2^n from Nat.pow_pos (by decide))).mpr ?_
    intro i hi
    exact hN n hn _ (Nat.le_trans (Finset.mem_range.mp hi) hR)
  apply (limsupRate_iff _).mp
  apply rateDown (rateOfTiny (tinyPair WG.Collection.tinyId sm).2)
  intro n
  calc
    _ ≤ ∑ _i ∈ Finset.range n, m n :=
      Finset.sum_le_sum (fun i hi => Finset.le_sup (f := fun i => b (i+1)) hi)
    _ = n * m n := by simp

/-- Read each letter at its own cost in the corresponding finite list.
The extra position in every layer permits empty lists. -/
theorem nil_book (seq : SequenceClaim) {H X : Type} (h : Gr H) (nilp : WG.Count.Nilpotent h)
    (f : X → H) (wt : X → ℕ) (pos : ∀ a, 0 < wt a) (small : SmallAlphabet wt) :
    ∃ C : ℕ → List H, Light C ∧ ∀ n u, total wt u ≤ n → readWord h f u ∈ C n := by
  classical
  let _ : Group H := asGroup h
  obtain ⟨C,rate,mem⟩ := small
  let b := fun i => (C i).length + 1
  let g := fun i j => (((C i)[j-1]?).map f).getD h.e
  have input : Roots (fun n => ∑ i ∈ Finset.range n, b (i+1)) :=
    prefix_sums (tinyPair (tinyOfRate rate) (tinyConst 1)).1
  obtain ⟨fin,slow⟩ := seq ((rawNilpotent_iff h).mp nilp) b (fun _ _ => Nat.succ_pos _) g input
  have slot (a : X) : ∃ j, legal b (wt a,j) ∧ g (wt a) j = f a := by
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem (mem (wt a) a (Nat.le_refl _))
    refine ⟨i+1,⟨pos a,Nat.succ_pos _,Nat.succ_le_succ (Nat.le_of_lt hi)⟩,?_⟩
    simp [g,List.getElem?_eq_getElem hi,e]
  choose j ok ev using slot
  let code := fun a => (wt a,j a)
  have cost (u : List X) : ((u.map code).map Prod.fst).sum = total wt u := by
    induction u with
    | nil => rfl
    | cons a u ih => rw [List.map_cons,List.map_cons,List.sum_cons,total,ih]
  have value (u : List X) :
      ((u.map code).map (fun a => g a.1 a.2)).prod = readWord h f u := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,readWord,ih]
      change g (wt a) (j a) * _ = _
      rw [ev]
      rfl
  let D := fun n => (fin n).toFinset.toList
  have light : Light D := by
    have e (n : ℕ) : (D n).length = (products b g n).ncard := by
      simp [D,Set.ncard_eq_toFinset_card _ (fin n)]
    unfold Light
    simp only [e]
    exact tinyOfRate ((limsupRate_iff _).mpr slow)
  refine ⟨_,lightCons light h.e,?_⟩
  intro n u t
  by_cases empty : u = []
  · subst u
    exact List.mem_cons.mpr (.inl rfl)
  apply List.mem_cons.mpr
  right
  rw [show D n = (fin n).toFinset.toList from rfl,Finset.mem_toList,Set.Finite.mem_toFinset]
  refine ⟨u.map code,by simpa using empty,?_,(cost u).trans_le t,value u⟩
  intro a ha
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  exact ok x

/-- A single coset state is sufficient alongside the subgroup value.
No growth theorem for virtually nilpotent groups is used here. -/
theorem virtual_paid (seq : SequenceClaim) {G : Type} {g : Gr G}
    (vg : VirtuallyNilpotent g) : Weighted g.m g.e := by
  intro L pos cov
  obtain ⟨H,h,nilp,⟨idx⟩⟩ := vg
  obtain ⟨R,T,rs,full⟩ := rewriteOfIndex idx (valOf (L := L))
  obtain ⟨D,light,book⟩ := nil_book seq h nilp T.output
    (fun a : R × Letters L => costOf a.2) (fun a => pos _ _ a.2.property)
    (finiteCopies rs full (paidAlphabet cov))
  let out := fun z r => g.m (T.incl z) (T.rep r)
  have rlight : Light (fun _ => rs) := tinyConst rs.length
  refine ⟨_,lightPairs out light rlight,?_⟩
  intro k x hx n hk
  obtain ⟨u,cu,vu⟩ := paidWord hx
  have hmem := book n (convert T T.start u) (by rw [rewriteCost,cu]; exact hk)
  have t := rewriteValue T T.start u
  rw [T.initial,g.left,vu] at t
  rw [t]
  exact pairMem out hmem (full (finish T T.start u))

open WG.Statement WG.Ideal

variable {M X G Y : Type} {s : Nat} {m : M → M → M} {I : M → Prop} {B : Nat → M → Prop}

/-- The entry attached to adjacent blocks costs the sum of both block costs. -/
theorem chain_from_sequences (seq : SequenceClaim) (g : Gr G) (vg : VirtuallyNilpotent g)
    (P : Y → X → Option G) (f : M → Option (X × G × Y))
    (closed : ∀ x y, I x → I y → I (m x y))
    (hom : ∀ x y, I x → I y → f (m x y) = reesMul g P (f x) (f y))
    (inj : ∀ x y, I x → I y → f x = f y → x = y)
    (inside : ∀ i x, B i x → I x) (pos : ∀ i x, B i x → 0 < i)
    (small : Covered B) : Covered (Chain m B) := by
  classical
  by_cases hM : Nonempty M
  · let back := fun v : Option (X × G × Y) =>
      if h : ∃ x, I x ∧ f x = v then Classical.choose h else Classical.choice hM
    have recover : ∀ x, I x → back (f x) = x := by
      intro x hx
      have h : ∃ z, I z ∧ f z = f x := ⟨x,hx,rfl⟩
      unfold back
      rw [dite_eq_left h]
      exact inj _ _ (Classical.choose_spec h).1 hx (Classical.choose_spec h).2
    let e := fun x y => edgeLabel g P (f x) (f y)
    let decode := fun x t y => back (restore g (f x) t (f y))
    obtain ⟨C,light,mem⟩ := coveredSegment small pos e (virtual_paid seq vg) decode
    refine ⟨_,lightCons light (back none),?_⟩
    intro k x hx n hk
    obtain ⟨hi,path⟩ := chainWalk g P f closed hom inside hx
    apply List.mem_cons.mpr
    rcases path with zero | ⟨i,a,b,t,w,eq⟩
    · left
      exact (recover x hi).symm.trans (congrArg back zero)
    · right
      apply mem k x _ n hk
      exact ⟨k,i,a,b,t,Nat.le_refl k,w,(congrArg back eq.symm).trans (recover x hi)⟩
  · exact ⟨fun _ => [],tinyConst 0,fun _ x => False.elim (hM ⟨x⟩)⟩

theorem ideal_from_sequences (seq : SequenceClaim) (A : Fin s → M)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (ideal : ∀ x y, I x ∨ I y → I (m x y))
    (g : Gr G) (vg : VirtuallyNilpotent g) (P : Y → X → Option G)
    (f : {x // I x} → Option (X × G × Y))
    (inj : ∀ a b, f a = f b → a = b)
    (hom : ∀ x y (hx : I x) (hy : I y),
      f ⟨m x y,ideal x y (.inl hx)⟩ = reesMul g P (f ⟨x,hx⟩) (f ⟨y,hy⟩))
    (slow : Subexponential (quotMul m I) (fun i => collapse I (A i))) :
    Subexponential m A := by
  classical
  have small : Covered (Outside m A I) :=
    outsideCover (collapse I) (collapseHom ideal) (collapseSep (I := I)) slow
  let F := fun x => if h : I x then f ⟨x,h⟩ else none
  have good : ∀ x (hx : I x), F x = f ⟨x,hx⟩ := by
    intro x hx
    unfold F
    rw [dite_eq_left hx]
  have mul : ∀ x y, I x → I y → F (m x y) = reesMul g P (F x) (F y) := by
    intro x y hx hy
    rw [good x hx,good y hy,good _ (ideal x y (.inl hx)),hom x y hx hy]
  have sep : ∀ x y, I x → I y → F x = F y → x = y := by
    intro x y hx hy eq
    rw [good x hx,good y hy] at eq
    exact congrArg Subtype.val (inj _ _ eq)
  apply scanSlow assoc small
  exact chain_from_sequences seq g vg P F (fun x y hx _ => ideal x y (.inl hx)) mul sep
    (fun _ _ h => h.1) (fun _ _ h => h.2.1) (packetCover small)

theorem exact_from_sequences (seq : SequenceClaim) {M X G Y : Type} {s : Nat} {m : M → M → M} {I : M → Prop}
    (A : Fin s → M)
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (ideal : ∀ x y, I x ∨ I y → I (m x y))
    (g : Gr G) (vg : VirtuallyNilpotent g) (P : Y → X → Option G)
    (f : {x // I x} → Option (X × G × Y))
    (inj : ∀ a b, f a = f b → a = b)
    (hom : ∀ x y (hx : I x) (hy : I y),
      f ⟨m x y,ideal x y (.inl hx)⟩ = reesMul g P (f ⟨x,hx⟩) (f ⟨y,hy⟩))
    (slow : ExactRate (quotMul m I) (fun i => collapse I (A i))) :
    ExactRate m A :=
  (exactRate_iff m A).mpr
    (ideal_from_sequences seq A assoc ideal g vg P f inj hom ((exactRate_iff _ _).mp slow))

theorem weak_from_sequences (seq : SequenceClaim) (A : Fin s → M) {I : M → Prop}
    (assoc : ∀ x y z, m (m x y) z = m x (m y z))
    (ideal : ∀ x y, I x ∨ I y → I (m x y))
    (g : Gr G) (vg : VirtuallyNilpotent g) (P : Y → X → Option G)
    (f : {x // I x} → Option (X × G × Y))
    (inj : ∀ a b, f a = f b → a = b)
    (hom : ∀ x y (hx : I x) (hy : I y),
      f ⟨m x y,ideal x y (.inl hx)⟩ = reesMul g P (f ⟨x,hx⟩) (f ⟨y,hy⟩))
    (slow : NoExpLower (quotMul m I) (fun i => collapse I (A i))) :
    NoExpLower m A :=
  (noExpLower_iff assoc).mpr (exact_from_sequences seq A assoc ideal g vg P f inj hom
    ((noExpLower_iff (quotAssoc assoc ideal)).mp slow))

/-- The forward implication of Theorem 5.2, using the given sequence
property in place of any independent proof of the two conjectures. -/
theorem ideal_of_sequence (seq : SequenceClaim) : IdealClaim := by
  intro M X G Y sem grp s A J vg P f inj hom slow
  simp only [quotient_ball_size] at slow
  simp only [positiveBall_eq]
  apply (weak_iff (· * ·) A).mpr
  refine weak_from_sequences seq (m := (· * ·)) (I := memberI J) A mul_assoc J.absorb
    (standardGr G) ((virtually_iff G).mpr vg) P f (fun _ _ e => inj e) ?_ ((weak_iff _ _).mp slow)
  intro x y hx hy
  rw [hom ⟨x,hx⟩ ⟨y,hy⟩,sandwich_eq]
end WG.Route52

namespace WG.History
open WG.Descent WG.Count
/-- All ones are in a single residue class. -/
def Spaced (w : List Bool) (m : ℕ) :=
  ∀ (i j : ℕ) (hi : i < w.length) (hj : j < w.length),
    w[i] = true → w[j] = true → i % m = j % m

def Allowed (B : ℕ → ℕ) (w : List Bool) :=
  ∀ h : ℕ, 0 < h → B h ≤ w.length → ∃ m ≥ h, Spaced w m

theorem allowed_factor {B : ℕ → ℕ} {u v x : List Bool}
    (a : Allowed B (u ++ x ++ v)) : Allowed B x := by
  intro h hh le
  obtain ⟨m,hm,s⟩ := a h hh (by simp only [List.length_append]; omega)
  refine ⟨m,hm,?_⟩
  intro i j hi hj ei ej
  have e (k : ℕ) (hk : k < x.length) (ek : x[k] = true) :
      (u ++ x ++ v)[u.length+k]'(by simp only [List.length_append]; omega) = true := by
    rw [List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega)]
    simpa using ek
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl u.length) (s _ _ _ _ (e i hi ei) (e j hj ej))

theorem blank_ok (B : ℕ → ℕ) (n : ℕ) : Allowed B (List.replicate n false) := by
  intro h _ _
  exact ⟨h,le_rfl,fun i j a b ei => by simp at ei⟩

def pack (n m : ℕ) {k : ℕ} (p : Fin k → Bool) : List Bool :=
  List.ofFn fun i : Fin n => if i.val % m = 0 then
    if e : i.val / m < k then p ⟨i.val/m,e⟩ else false else false

theorem pack_spaced (n m : ℕ) {k : ℕ} (p : Fin k → Bool) : Spaced (pack n m p) m := by
  intro i j hi hj ei ej
  simp only [pack,List.getElem_ofFn] at ei ej
  by_cases hi : i % m = 0
  · by_cases hj : j % m = 0
    · exact hi.trans hj.symm
    · simp [hj] at ej
  · simp [hi] at ei

theorem pack_injective {k n m : ℕ} (hm : 0 < m) (le : k*m ≤ n) :
    Function.Injective (pack n m (k := k)) := by
  intro p q e
  funext i
  have small := (Nat.mul_lt_mul_of_pos_right i.isLt hm).trans_le le
  have hp : i.val*m < (pack n m p).length := by simpa [pack] using small
  have eq := List.getElem_of_eq e hp
  simpa [pack,Nat.mul_div_cancel _ hm,i.isLt] using eq

theorem threshold {b : ℕ → ℕ} (t : Tiny b) :
    ∃ B : ℕ → ℕ, ∀ h : ℕ, 0 < h → ∀ n ≥ B h, (b n).size * h ≤ n := by
  have e : ∀ h : ℕ, ∃ N : ℕ, 0 < h → ∀ n ≥ N, (b n).size * h ≤ n := by
    intro h
    obtain ⟨M,w⟩ := t (h*3+1) (by omega)
    refine ⟨(M+1)*h,?_⟩
    intro hh n hn
    have lo := (Nat.le_div_iff_mul_le hh).mpr hn
    have hi := (Nat.div_lt_iff_lt_mul hh).mp (show n/h < n/h+1 by omega)
    have l : n ≤ (h*3+1)*(n/h) := by
      have z := Nat.mul_le_mul_right h (show 1 ≤ n/h by omega)
      rw [Nat.add_mul,Nat.one_mul] at hi
      have extra := Nat.mul_le_mul_right h (show n/h ≤ 2*(n/h) by omega)
      rw [Nat.one_mul] at z
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm,Nat.mul_comm h (n/h)]
      omega
    exact (Nat.le_div_iff_mul_le hh).mp (Nat.size_le.mpr (w _ (by omega : M ≤ n/h) _ l))
  exact ⟨fun h => (e h).choose,fun h => (e h).choose_spec⟩

/-- A bounded description of every short factor. -/
abbrev Book (R N : ℕ) := Fin (R+1) × Fin (R+2) × Fin (R+1) × (Fin N → Bool)
def unpack (R N : ℕ) (z : Book R N) :=
  List.ofFn fun i : Fin z.1.val =>
    if i.val % z.2.1.val = z.2.2.1.val then
      if e : i.val / z.2.1.val < N then z.2.2.2 ⟨_,e⟩ else false else false

theorem describe (B : ℕ → ℕ) {R h n : ℕ} (hh : 0 < h) (hr : R ≤ h*n)
    (w : List Bool) (hw : Allowed B w) (l : w.length ≤ R) :
    ∃ z : Book R (n+B h+1), unpack _ _ z = w := by
  have desc : ∃ m : ℕ, 0 < m ∧ m ≤ R+1 ∧ Spaced w m ∧
      ∀ i < w.length, i/m < n+B h+1 := by
    by_cases big : B h ≤ w.length
    · obtain ⟨m,hm,sp⟩ := hw h hh big
      by_cases bounded : m ≤ R+1
      · refine ⟨m,by omega,bounded,sp,?_⟩
        intro i hi
        have lim : i < n*m := (hi.trans_le (l.trans hr)).trans_le (by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hm)
        exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr lim).trans_le (by omega)
      · refine ⟨R+1,by omega,le_rfl,?_,fun i hi => by rw [Nat.div_eq_of_lt (by omega)]; omega⟩
        intro i j hi hj ei ej
        have eq := sp i j hi hj ei ej
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
        rw [eq]
    · exact ⟨1,by omega,by omega,fun i j _ _ _ _ => by omega,fun i hi => by rw [Nat.div_one]; omega⟩
  obtain ⟨m,mp,mb,sp,lt⟩ := desc
  have residue : ∃ r < m, ∀ i (hi : i < w.length), w[i] = true → i % m = r := by
    by_cases ex : ∃ j, ∃ hj : j < w.length, w[j] = true
    · obtain ⟨j,hj,e⟩ := ex
      exact ⟨j%m,Nat.mod_lt _ mp,fun i hi ei => sp i j hi hj ei e⟩
    · exact ⟨0,mp,fun i hi e => (ex ⟨i,hi,e⟩).elim⟩
  obtain ⟨r,rm,ok⟩ := residue
  let payload : Fin (n+B h+1) → Bool := fun j => w[m*j.val+r]?.getD false
  refine ⟨(⟨w.length,by omega⟩,⟨m,by omega⟩,⟨r,by omega⟩,payload),?_⟩
  apply List.ext_getElem (by simp [unpack])
  intro i _ hi
  simp only [unpack,List.getElem_ofFn,dite_eq_left (lt i hi)]
  by_cases e : i % m = r
  · have eq := Nat.div_add_mod i m
    rw [e] at eq
    simp [e,payload,eq, List.getElem?_eq_getElem hi]
  · simp [e,Bool.eq_false_iff.mpr (fun a => e (ok i hi a))]

def slice (B : ℕ → ℕ) (R : ℕ) := {w : List Bool | Allowed B w ∧ w.length ≤ R}

theorem slice_bound (B : ℕ → ℕ) {h n R : ℕ} (hh : 0 < h) (hr : R ≤ h*n) :
    (slice B R).Finite ∧ (slice B R).ncard ≤
      (R+1)*((R+2)*((R+1)*2^(n+B h+1))) := by
  let U := unpack R (n+B h+1)
  have sb : slice B R ⊆ U '' Set.univ := by
    rintro w ⟨a,b⟩
    obtain ⟨z,hz⟩ := describe B hh hr w a b
    exact ⟨z,Set.mem_univ _,hz⟩
  have fin := (Set.finite_univ (α := Book R (n+B h+1))).image U
  refine ⟨fin.subset sb, (Set.ncard_le_ncard sb fin).trans ?_⟩
  refine (Set.ncard_image_le (f := U) Set.finite_univ).trans ?_
  simp [Book,Set.ncard_univ,Nat.card_eq_fintype_card]

theorem slice_small (B : ℕ → ℕ) : Tiny (fun R => (slice B R).ncard) := by
  intro h hh
  have poly : Tiny (fun R => (R+1)*((R+2)*(R+1))) :=
    tinyOfRate (polyRate (.mul (.add .id (.const 1)) (.mul (.add .id (.const 2)) (.add .id (.const 1)))))
  obtain ⟨N,c⟩ := poly (h*3) (by omega)
  refine ⟨3*(N+B (h*3)+4),?_⟩
  intro n hn R hr
  let k := n/3+1
  have le : R ≤ h*3*k := hr.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by unfold k; omega))
  have t := (slice_bound B (by omega : 0 < h*3) le).2
  apply t.trans_lt
  rw [← Nat.mul_assoc (R+2),← Nat.mul_assoc (R+1)]
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (c k (by unfold k;omega) R le) (by positivity))
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
end WG.History

namespace WG.History
open WG.Descent WG.Count
open scoped Classical
noncomputable section
def trim (B : ℕ → ℕ) (w : List Bool) : Option (List Bool) :=
  if Allowed B w then some w else none

theorem trims (B : ℕ → ℕ) (x y : List Bool) :
    trim B (x++y) = (trim B x).bind (fun u => (trim B y).bind (fun v => trim B (u++v))) := by
  by_cases a : Allowed B x
  · by_cases b : Allowed B y
    · simp [trim,a,b]
    · have t : ¬Allowed B (x++y) := fun h => b (allowed_factor (u := x) (v := []) (by simpa using h))
      simp [trim,a,b,t]
  · have t : ¬Allowed B (x++y) := fun h => a (allowed_factor (u := []) (v := y) (by simpa using h))
    simp [trim,a,t]

def Token (B : ℕ → ℕ) := Quotient (Setoid.ker (trim B))
variable {B : ℕ → ℕ}
def tok (B : ℕ → ℕ) (w : List Bool) : Token B := Quotient.mk _ w
theorem tok_eq {x y : List Bool} : tok B x = tok B y ↔ trim B x = trim B y :=
  ⟨Quotient.exact, fun a => Quotient.sound (s := Setoid.ker (trim B)) a⟩
theorem tok_exact {x y : List Bool} (hx : Allowed B x) (e : tok B x = tok B y) : x = y := by
  have a := tok_eq.mp e
  by_cases hy : Allowed B y <;> simp [trim,hx,hy] at a
  exact a

@[instance_reducible] def tokenMonoid (B : ℕ → ℕ) : Monoid (Token B) where
  one := tok B []
  mul := Quotient.lift₂ (s₁ := Setoid.ker (trim B)) (s₂ := Setoid.ker (trim B))
    (fun x y => tok B (x++y)) (by
      intro a b c d x y
      change trim B a = trim B c at x
      change trim B b = trim B d at y
      apply tok_eq.mpr
      rw [trims,trims B c d,x,y])
  one_mul := by intro x; exact Quotient.inductionOn x (fun _ => rfl)
  mul_one := by intro x; exact Quotient.inductionOn x (fun a => congrArg (tok B) (List.append_nil a))
  mul_assoc := by
    intro x y z
    refine Quotient.inductionOn x ?_
    intro a
    refine Quotient.inductionOn y ?_
    intro b
    exact Quotient.inductionOn z (fun c => congrArg (tok B) (List.append_assoc a b c))
attribute [local instance] tokenMonoid

theorem tok_mul (B : ℕ → ℕ) (x y : List Bool) : tok B x * tok B y = tok B (x++y) := rfl

def zone (B : ℕ → ℕ) (n : ℕ) := tok B '' {w : List Bool | w.length ≤ n}

theorem zone_bound (B : ℕ → ℕ) (n : ℕ) :
    (zone B n).Finite ∧ (zone B n).ncard ≤ (slice B n).ncard + 1 := by
  have e : ∃ z : Token B, ∀ w, ¬Allowed B w → tok B w = z := by
    by_cases t : ∃ w, ¬Allowed B w
    · obtain ⟨v,hv⟩ := t
      exact ⟨tok B v,fun w hw => tok_eq.mpr (by simp [trim,hv,hw])⟩
    · exact ⟨1,fun w hw => (t ⟨w,hw⟩).elim⟩
  obtain ⟨z,hz⟩ := e
  have s : zone B n ⊆ tok B '' slice B n ∪ {z} := by
    rintro _ ⟨w,le,rfl⟩
    by_cases a : Allowed B w
    · exact Or.inl ⟨w,⟨a,le⟩,rfl⟩
    · exact Or.inr (hz w a)
  have f := (slice_bound B (by decide : 0 < 1) (by simp : n ≤ 1*n)).1
  have fin := (f.image (tok B)).union (Set.finite_singleton z)
  refine ⟨fin.subset s,(Set.ncard_le_ncard s fin).trans ((Set.ncard_union_le _ _).trans ?_)⟩
  exact Nat.add_le_add (Set.ncard_image_le f) (by simp)

def Badge (L : ℕ) := Option (Option (Fin L))
variable {L : ℕ}
def merge : Badge L → Badge L → Badge L
  | some none, y => y
  | x, some none => x
  | _, _ => none

@[instance_reducible] def badgeMonoid (L : ℕ) : Monoid (Badge L) where
  one := some none
  mul := merge
  one_mul := by intro x; rfl
  mul_one := by rintro (_|(_|_)) <;> rfl
  mul_assoc := by rintro (_|(_|_)) (_|(_|_)) (_|(_|_)) <;> rfl
attribute [local instance] badgeMonoid

abbrev Carrier (B : ℕ → ℕ) (L : ℕ) := Token B × Token B × Badge L
def region (B : ℕ → ℕ) (L n : ℕ) : Set (Carrier B L) := zone B n ×ˢ zone B n ×ˢ Set.univ

theorem region_bound (B : ℕ → ℕ) (L : ℕ) :
    (∀ n, (region B L n).Finite) ∧ Tiny (fun n => (region B L n).ncard) := by
  let : Finite (Badge L) := inferInstanceAs (Finite (Option (Option (Fin L))))
  have f n := (zone_bound B n).1
  refine ⟨fun n => (f n).prod ((f n).prod Set.finite_univ),?_⟩
  have a : Tiny (fun n => (zone B n).ncard) := by
    intro h hh
    obtain ⟨N,t⟩ := (tinyPair (slice_small B) (tinyConst 1)).1 h hh
    exact ⟨N,fun n hn i hi => (zone_bound B i).2.trans_lt (t n hn i hi)⟩
  simp only [region,Set.ncard_prod]
  exact (tinyPair a (tinyPair a (tinyConst _)).2).2

def stamp (B : ℕ → ℕ) (w : List Bool) (z : Option (Fin L)) : Carrier B L :=
  (tok B (List.replicate w.length false),tok B w,some z)

theorem stamp_inj {u w : List Bool} {z t : Option (Fin L)}
    (a : Allowed B u) (e : stamp B u z = stamp B w t) : u = w ∧ z = t :=
  ⟨tok_exact a (congrArg (fun x : Carrier B L => x.2.1) e),
    Option.some.inj (congrArg (fun x : Carrier B L => x.2.2) e)⟩

theorem stamp_length {w u : List Bool} {z : Option (Fin L)} {v : Token B × Badge L}
    (e : stamp B w z = (tok B u, v)) : w.length = u.length := by
  have h := tok_exact (blank_ok B w.length) (congrArg Prod.fst e)
  simpa using congrArg List.length h

theorem stamp_ne {w : List Bool} {z : Option (Fin L)} (len : 0 < w.length) : stamp B w z ≠ 1 := by
  intro h
  have e : w.length = ([] : List Bool).length := stamp_length (u := []) (v := (1,1)) h
  rw [List.length_nil] at e
  omega

def Letter (B : ℕ → ℕ) (L : ℕ) (a : Carrier B L) : Prop :=
  a ∈ region B L 1 ∧ a.2.2 ≠ none

theorem zone_mul {n : ℕ} {a b : Token B} (ha : a ∈ zone B 1) (hb : b ∈ zone B n) :
    a*b ∈ zone B (n+1) := by
  obtain ⟨x,(hx : x.length ≤ 1),rfl⟩ := ha
  obtain ⟨y,(hy : y.length ≤ n),rfl⟩ := hb
  exact ⟨x++y,show (x++y).length ≤ n+1 by simp; omega,rfl⟩

theorem short_word (B : ℕ → ℕ) (L : ℕ) (w : List (Carrier B L))
    (h : ∀ a ∈ w, Letter B L a) : w.prod ∈ region B L w.length := by
  induction w with
  | nil => exact ⟨⟨[],Nat.le_refl 0,rfl⟩,⟨[],Nat.le_refl 0,rfl⟩,Set.mem_univ _⟩
  | cons x w ih =>
    have a := (h x (by simp)).1
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨zone_mul a.1 b.1,zone_mul a.2.1 b.2.1,Set.mem_univ _⟩

theorem stamp_minimal {w : List Bool} {z : Option (Fin L)} (l : List (Carrier B L))
    (h : ∀ a ∈ l, Letter B L a) (e : l.prod = stamp B w z) : w.length ≤ l.length := by
  obtain ⟨u,(h : u.length ≤ l.length),t⟩ := (short_word B L l h).1
  have a := tok_exact (blank_ok B w.length)
    (show tok B (List.replicate w.length false) = tok B u from (congrArg Prod.fst e).symm.trans t.symm)
  simpa [← a] using h
end
end WG.History

namespace WG.History
open WG.Descent WG.Count
noncomputable section
attribute [local instance] tokenMonoid badgeMonoid
variable {B : ℕ → ℕ} {L : ℕ}

theorem stamp_word (B : ℕ → ℕ) (w : List Bool) (ne : w ≠ []) (z : Option (Fin L)) :
    ∃ l : List (Carrier B L), (∀ a ∈ l, Letter B L a) ∧ l.length = w.length ∧ l.prod = stamp B w z := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    cases w with
    | nil =>
      refine ⟨[stamp B [x] z],?_,rfl,by simp⟩
      simp only [List.mem_singleton,forall_eq]
      exact ⟨⟨⟨[false],Nat.le_refl 1,rfl⟩,⟨[x],Nat.le_refl 1,rfl⟩,Set.mem_univ _⟩,by intro e;cases e⟩
    | cons y w =>
      obtain ⟨l,hl,len,e⟩ := ih (by simp)
      let a : Carrier B L := (tok B [false],tok B [x],1)
      refine ⟨a::l,?_,by simp [len],?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact ⟨⟨⟨[false],Nat.le_refl 1,rfl⟩,⟨[x],Nat.le_refl 1,rfl⟩,Set.mem_univ _⟩,by intro e;cases e⟩
        · exact hl t h
      · rw [List.prod_cons,e]
        rfl

def Layers (b : ℕ → ℕ) (B : ℕ → ℕ) (L : ℕ) :=
  ∀ n, 0 < n → ∃ f : Fin (b n) → List Bool × Option (Fin L),
    Function.Injective f ∧ ∀ i, (f i).1.length = n ∧ Allowed B (f i).1

theorem encode_layers {b : ℕ → ℕ} (pos : ∀ n, 1 ≤ n → 0 < b n) (tiny : Tiny b) :
    ∃ B L, Layers b B L := by
  obtain ⟨B,t⟩ := threshold tiny
  obtain ⟨L,c⟩ := intervalBound b (B 1)
  refine ⟨B,L,?_⟩
  intro n hn
  by_cases small : n < B 1
  · refine ⟨fun i => (List.replicate n false,some ⟨i.val,i.isLt.trans_le (c n small.le)⟩),?_,
      fun _ => ⟨List.length_replicate,blank_ok B n⟩⟩
    intro i j eq
    exact Fin.ext (congrArg (fun a : Fin L => a.val) (Option.some.inj (congrArg Prod.snd eq)))
  let k := (b n).size
  let m := n/k
  have kp : 0 < k := Nat.lt_size.mpr (by rw [pow_zero];exact pos n hn)
  have step (h : ℕ) (hh : 0 < h) (l : B h ≤ n) : h ≤ m :=
    (Nat.le_div_iff_mul_le kp).mpr (by rw [Nat.mul_comm]; exact t h hh n l)
  have mp := step 1 (by decide) (by omega)
  have bd : k*m ≤ n := Nat.mul_div_le n k
  let F := Fintype.equivFin (Fin k → Bool)
  have cap : b n ≤ Fintype.card (Fin k → Bool) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (Nat.size_le.mp (show (b n).size ≤ k from le_rfl)).le
  let bit := fun i : Fin (b n) => F.symm ⟨i.val,i.isLt.trans_le cap⟩
  refine ⟨fun i => (pack n m (bit i),none),?_,?_⟩
  · intro i j eq
    have a : bit i = bit j := pack_injective mp bd (congrArg Prod.fst eq)
    exact Fin.ext (congrArg (fun a : Fin (Fintype.card (Fin k → Bool)) => a.val) (F.symm.injective a))
  · intro i
    refine ⟨by simp [pack],?_⟩
    intro h hh le
    exact ⟨m,step h hh (by simpa [pack] using le),pack_spaced n m (bit i)⟩

theorem shells {b : ℕ → ℕ} (l : Layers b B L) :
    ∃ f : Label b → Carrier B L, Function.Injective f ∧ (∀ a, f a ≠ 1) ∧
      ∀ a, (∃ w, (∀ x ∈ w, Letter B L x) ∧ List.length w = weight b a ∧ w.prod = f a) ∧
        ∀ w, (∀ x ∈ w, Letter B L x) → List.prod w = f a → weight b a ≤ w.length := by
  let g := fun i => (l (i+1) (Nat.succ_pos _)).choose
  have info i := (l (i+1) (Nat.succ_pos _)).choose_spec
  let f := fun a : Label b => stamp B (g a.1 a.2).1 (g a.1 a.2).2
  refine ⟨f,?_,fun i => stamp_ne (by rw [((info i.1).2 i.2).1]; omega),?_⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have e := stamp_inj ((info i).2 x).2 eq
    have len := congrArg List.length e.1
    rw [((info i).2 x).1,((info j).2 y).1] at len
    have : i = j := by omega
    subst j
    have : x = y := (info i).1 (Prod.ext e.1 e.2)
    subst y
    rfl
  · rintro ⟨i,x⟩
    have len : (g i x).1.length = i+1 := ((info i).2 x).1
    obtain ⟨w,hw,le,eq⟩ := stamp_word B (g i x).1 (by intro e; rw [e] at len; simp at len) (g i x).2
    refine ⟨⟨w,hw,le.trans len,eq⟩,?_⟩
    intro v hv ev
    exact len.symm.le.trans (stamp_minimal v hv ev)

end
end WG.History

namespace WG.History
noncomputable section
attribute [local instance] tokenMonoid badgeMonoid
variable {B : ℕ → ℕ} {L : ℕ}

/-- The simultaneous generating set moves all three coordinates in one step. -/
theorem peel {n : ℕ} {x : Token B} (h : x ∈ zone B (n+1)) :
    ∃ a ∈ zone B 1, ∃ b ∈ zone B n, a*b = x := by
  obtain ⟨w,(le : w.length ≤ n+1),rfl⟩ := h
  cases w with
  | nil => exact ⟨_,⟨[],Nat.zero_le _,rfl⟩,_,⟨[],Nat.zero_le _,rfl⟩,rfl⟩
  | cons a w =>
    exact ⟨_,⟨[a],Nat.le_refl 1,rfl⟩,_,⟨w,Nat.le_of_succ_le_succ le,rfl⟩,rfl⟩

theorem simultaneous {n : ℕ} {u v : Token B} (a : u ∈ zone B (n+1))
    (b : v ∈ zone B (n+1)) (z : Option (Fin L)) :
    ∃ l : List (Carrier B L), (∀ x ∈ l, Letter B L x) ∧ l.length = n+1 ∧
      l.prod = (u,v,some z) := by
  induction n generalizing u v with
  | zero =>
    refine ⟨[(u,v,some z)],?_,rfl,by rw [List.prod_singleton]; rfl⟩
    simp only [List.mem_singleton,forall_eq]
    exact ⟨⟨a,b,Set.mem_univ _⟩,Option.some_ne_none _⟩
  | succ n ih =>
    obtain ⟨p,hp,u,hu,rfl⟩ := peel a
    obtain ⟨q,hq,v,hv,rfl⟩ := peel b
    obtain ⟨l,h,len,e⟩ := ih hu hv
    refine ⟨(p,q,1)::l,?_,by simp [len],?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|i
      · exact ⟨⟨hp,hq,Set.mem_univ _⟩,Option.some_ne_none _⟩
      · exact h x i
    · rw [List.prod_cons,e];rfl

def shell (B : ℕ → ℕ) (L n : ℕ) (t : Carrier B L) :=
  (∃ l : List (Carrier B L), (∀ x ∈ l, Letter B L x) ∧ l.length = n ∧ l.prod = t) ∧
    ∀ l : List (Carrier B L), (∀ x ∈ l, Letter B L x) → l.prod = t → n ≤ l.length

/-- D and the interior Di on p. 687 fall inside the earlier ball. -/
theorem not_next_shell {n : ℕ} {u v : Token B} (a : u ∈ zone B (n+1))
    (b : v ∈ zone B (n+1)) (z : Option (Fin L)) :
    ¬shell B L (n+2) (u,v,some z) := by
  obtain ⟨l,h,len,e⟩ := simultaneous a b z
  intro f
  have := f.2 l h e
  omega
end
end WG.History

namespace WG.History
open WG.Journal WG.Extension

structure Stage {T G : Type} (χ : T → G) where
  raw : Ext T G

variable {T G : Type} [Monoid T] [Group G] (χ : T → G)

def extOut (t : T) : Stage χ := ⟨.out t⟩
def extBox (a : T) (g : G) (b : T) : Stage χ := ⟨.box a g b⟩

@[instance_reducible] def stageMonoid : Monoid (Stage χ) where
  one := extOut χ 1
  mul x y := ⟨times (· * ·) (· * ·) χ x.raw y.raw⟩
  one_mul := by rintro ⟨a⟩; change Stage.mk (times (· * ·) (· * ·) χ (.out 1) a) = _; cases a <;> simp [times]
  mul_one := by rintro ⟨a⟩; change Stage.mk (times (· * ·) (· * ·) χ a (.out 1)) = _; cases a <;> simp [times]
  mul_assoc := fun x y z => congrArg Stage.mk
    (associative (· * ·) (· * ·) χ mul_assoc mul_assoc x.raw y.raw z.raw)
attribute [local instance] stageMonoid

def boxes : TwoSided (Stage χ) where
  carrier := {x | match x.raw with | .out _ => False | .box .. => True}
  absorb := by
    rintro ⟨_|_⟩ ⟨_|_⟩ h
    · exact h.elim id id
    all_goals exact True.intro

def point (g : G) := extBox χ 1 g 1

omit [Group G] in
theorem pin : Function.Injective (point χ) := by
  intro a b h
  exact (Ext.box.inj (congrArg Stage.raw h)).2.1

theorem sandwich_point (x y : G) (t : T) :
    point χ x * extOut χ t * point χ y = point χ (x * χ t * y) := by
  change extBox χ 1 (x * χ (1*t*1) * y) 1 = _
  simp [point]

theorem idempotent (h : χ 1 = 1) : point χ 1 * point χ 1 = point χ 1 := by
  change extBox χ 1 ((1:G) * χ (1*1) * 1) 1 = _
  simp [point,h]

/-- Change of coordinates from stored boxes to the sandwich entries on p. 686. -/
def printP (v u : T) := some ((χ v)⁻¹ * χ (v*u) * (χ u)⁻¹)
def coords (x : Stage χ) : Option (T × G × T) :=
  match x.raw with
  | .out _ => none
  | .box a g b => some (a,χ a * g * χ b,b)

theorem normalP (e : χ 1 = 1) (a : T) :
    printP χ 1 a = some 1 ∧ printP χ a 1 = some 1 := by simp [printP,e]

theorem coords_left (a u v : T) (g : G) :
    coords χ (extOut χ a * extBox χ u g v) =
    some (a*u,χ (a*u) * (χ u)⁻¹ * (χ u * g * χ v),v) := by
  change some (a*u,χ (a*u) * g * χ v,v) = _
  simp [mul_assoc]

theorem coords_right (a u v : T) (g : G) :
    coords χ (extBox χ u g v * extOut χ a) =
    some (u,χ u * g * χ v * (χ v)⁻¹ * χ (v*a),v*a) := by
  change some (u,χ u * g * χ (v*a),v*a) = _
  simp [mul_assoc]

theorem coords_inj : Function.Injective (fun x : (boxes χ).carrier => coords χ x.val) := by
  rintro ⟨⟨_|⟨a,g,b⟩⟩,hx⟩ ⟨⟨_|⟨c,k,d⟩⟩,hy⟩ eq
  · exact (show False from hx).elim
  · exact (show False from hx).elim
  · exact (show False from hy).elim
  · change some (a,χ a*g*χ b,b) = some (c,χ c*k*χ d,d) at eq
    simp only [Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,e,rfl⟩ := eq
    have : g = k := mul_left_cancel (mul_right_cancel e)
    subst k
    rfl

theorem coords_mul (x y : (boxes χ).carrier) :
    coords χ (x.val*y.val) = sandwich (printP χ) (coords χ x.val) (coords χ y.val) := by
  rcases x with ⟨⟨_|⟨a,g,b⟩⟩,hx⟩
  · exact (show False from hx).elim
  rcases y with ⟨⟨_|⟨c,k,d⟩⟩,hy⟩
  · exact (show False from hy).elim
  change some (a,χ a*(g*χ (b*c)*k)*χ d,d) =
    some (a,χ a*g*χ b*((χ b)⁻¹*χ (b*c)*(χ c)⁻¹)*(χ c*k*χ d),d)
  simp [mul_assoc]

/-- Explicitly recover the true quotient ball, even though the ideal
may have many points not attained by the generating family. -/
theorem mapped_ball {M N : Type} [Semigroup M] [Semigroup N] {s : ℕ}
    (f : M → N) (mul : ∀ x y, f (x*y) = f x*f y) (A : Fin s → M) (n : ℕ) :
    positiveBall (f ∘ A) n = f '' positiveBall A n := by
  have word (u : M) (w : List (Fin s)) :
      w.foldl (fun x i => x * f (A i)) (f u) = f (w.foldl (fun x i => x * A i) u) := by
    induction w generalizing u with
    | nil => rfl
    | cons i w ih => rw [List.foldl_cons,List.foldl_cons,← mul,ih]
  ext z
  constructor
  · rintro ⟨i,w,l,rfl⟩
    exact ⟨_,⟨i,w,l,rfl⟩,(word _ w).symm⟩
  · rintro ⟨_,⟨i,w,l,rfl⟩,rfl⟩
    exact ⟨i,w,l,word _ w⟩

theorem concat_ball {M : Type} [Semigroup M] {s : ℕ} {A : Fin s → M}
    {n k : ℕ} {x y : M} (a : x ∈ positiveBall A n) (b : y ∈ positiveBall A k) :
    x*y ∈ positiveBall A (n+k) := by
  obtain ⟨i,v,hv,rfl⟩ := a
  obtain ⟨j,w,hw,rfl⟩ := b
  refine ⟨i,v++j::w,by simp;omega,?_⟩
  rw [List.foldl_append,List.foldl_cons,fold_prefix]

theorem from_prod {M : Type} [Monoid M] {s : ℕ} {A : Fin s → M}
    (w : List M) (ne : w ≠ []) (mem : ∀ x ∈ w, x ∈ Set.range A) :
    w.prod ∈ positiveBall A w.length := by
  induction w with
  | nil => contradiction
  | cons x w ih =>
    obtain ⟨i,rfl⟩ := mem x (by simp)
    have a : A i ∈ positiveBall A 1 := ⟨i,[],by simp,rfl⟩
    by_cases e : w = []
    · simpa [e] using a
    · simpa [Nat.add_comm] using concat_ball a
        (ih e (fun t ht => mem t (List.mem_cons_of_mem _ ht)))

end WG.History


namespace WG.History
open WG.Journal WG.Count WG.MathBridge WG.Descent
attribute [local instance] tokenMonoid badgeMonoid stageMonoid reesSemigroup
variable {B : ℕ → ℕ} {L s : ℕ} {G : Type} [Group G] (χ : Carrier B L → G)

noncomputable def generators := insert (point χ 1) (extOut χ '' {x | Letter B L x})

theorem enum_gen : ∃ n, ∃ A : Fin n → Stage χ, Set.range A = generators χ := by
  classical
  have hf : (generators χ).Finite :=
    (Set.Finite.image (extOut χ) (((region_bound B L).1 1).subset (t := {x | Letter B L x}) (fun _ h => h.1))).insert _
  let := hf.fintype
  let e := (Fintype.equivFin (generators χ)).symm
  refine ⟨_,fun i => (e i).val,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro h
    exact ⟨e.symm ⟨x,h⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

theorem spread {n k : ℕ} (le : n ≤ k) : region B L n ⊆ region B L k := by
  have z : zone B n ⊆ zone B k := by
    rintro _ ⟨w,(a : w.length ≤ n),rfl⟩
    exact ⟨w,a.trans le,rfl⟩
  exact fun _ h => ⟨z h.1,z h.2.1,h.2.2⟩

theorem where_prod (w : List (Stage χ)) (h : ∀ t ∈ w, t ∈ generators χ) :
    w.prod ∈ (boxes χ).carrier ∨ ∃ a ∈ region B L w.length, w.prod = extOut χ a := by
  induction w with
  | nil => exact Or.inr ⟨1,⟨⟨[],Nat.le_refl 0,rfl⟩,⟨[],Nat.le_refl 0,rfl⟩,Set.mem_univ _⟩,rfl⟩
  | cons t w ih =>
    rw [List.prod_cons]
    rcases ih (fun a ha => h _ (List.mem_cons_of_mem t ha)) with hi | ⟨a,ha,e⟩
    · exact Or.inl ((boxes χ).absorb _ _ (.inr hi))
    rcases h t (by simp) with rfl | ⟨b,hb,rfl⟩
    · exact Or.inl ((boxes χ).absorb _ _ (.inl True.intro))
    · exact Or.inr ⟨b*a,⟨zone_mul hb.1.1 ha.1,zone_mul hb.1.2.1 ha.2.1,Set.mem_univ _⟩,by rw [e];rfl⟩

theorem positive_prod {M : Type} [Monoid M] (A : Fin s → M) {n : ℕ} {z : M}
    (hz : z ∈ positiveBall A n) :
    ∃ w : List M, w.length ≤ n ∧ (∀ a ∈ w, a ∈ Set.range A) ∧ w.prod = z := by
  have app (v : M) (w : List (Fin s)) :
      w.foldl (fun x i => x * A i) v = v * (w.map A).prod := by
    induction w generalizing v with
    | nil => simp
    | cons i w ih => rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]
  obtain ⟨i,w,l,rfl⟩ := hz
  refine ⟨(i::w).map A,by simp; omega,?_,?_⟩
  · intro a h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨j,rfl⟩
  · rw [app,List.map_cons,List.prod_cons]

theorem quotient_tiny (A : Fin s → Stage χ) (gen : Set.range A = generators χ) :
    Tiny (fun n => (positiveBall (project (boxes χ) ∘ A) n).ncard) := by
  let J := boxes χ
  let p := project J
  have est (n : ℕ) : (positiveBall (p ∘ A) n).ncard ≤ (region B L n).ncard + 1 := by
    rw [mapped_ball p (project_mul J)]
    have sb : p '' positiveBall A n ⊆ (p ∘ extOut χ) '' region B L n ∪ {p (point χ 1)} := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨w,le,hw,rfl⟩ := positive_prod A hz
      rw [gen] at hw
      rcases where_prod χ w hw with h|⟨a,ha,e⟩
      · exact Or.inr ((class_eq J _ _).mpr (.inr ⟨h,True.intro⟩))
      · exact Or.inl ⟨a,spread le ha,congrArg p e.symm⟩
    have f := (region_bound B L).1 n
    have f' := (f.image (p ∘ extOut χ)).union (Set.finite_singleton (p (point χ 1)))
    exact (Set.ncard_le_ncard sb f').trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_image_le f) (by simp)))
  intro h hh
  obtain ⟨N,u⟩ := (tinyPair (region_bound B L).2 (tinyConst 1)).1 h hh
  exact ⟨N,fun n hn R hr => (est R).trans_lt (u n hn R hr)⟩
end WG.History

namespace WG.History

/-- The free group modulo γ_(m+1) works for arbitrary sets of labels. -/
theorem free_step {H : Type} [Group H] (nil : Group.IsNilpotent H)
    {X : Type} (a : X → H) :
    ∃ (Q : Type) (_ : Group Q), Group.IsNilpotent Q ∧
      ∃ (x : X → Q) (p : Q →* H), ∀ i, p (x i) = a i := by
  obtain ⟨m,c⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp nil
  let N := (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries m
  let Q := FreeGroup X ⧸ N
  let u : FreeGroup X →* Q := QuotientGroup.mk' N
  have killed : N ≤ (FreeGroup.lift a).ker := by
    intro t ht
    have small : Subgroup.map (FreeGroup.lift a) N ≤ ⊥ := by
      unfold N
      rw [Subgroup.map_lowerCentralSeries,← c]
      exact Subgroup.lowerCentralSeries_mono m le_top
    exact Subgroup.mem_bot.mp (small ⟨t,ht,rfl⟩)
  refine ⟨Q,inferInstance,?_,fun i => u (FreeGroup.of i),
    QuotientGroup.lift N (FreeGroup.lift a) killed,fun i => ?_⟩
  · apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    refine ⟨m,?_⟩
    have full : Subgroup.map u ⊤ = ⊤ := by
      rw [Subgroup.map_top]
      exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
    rw [← full,← Subgroup.map_lowerCentralSeries]
    apply le_bot_iff.mp
    rintro _ ⟨t,ht,rfl⟩
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff t).mpr ht)
  · exact (QuotientGroup.lift_mk N _ _).trans FreeGroup.lift_apply_of
end WG.History

namespace WG.History
open WG.Journal WG.Count WG.MathBridge WG.Descent
attribute [local instance] tokenMonoid badgeMonoid stageMonoid reesSemigroup
variable {B : ℕ → ℕ} {L s : ℕ} {G : Type} [Group G] (χ : Carrier B L → G)
variable {b : ℕ → ℕ}

/-- The word e t1 e ... tr e pays one separator per occurrence plus one. -/
theorem packet (A : Fin s → Stage χ) (gen : Set.range A = generators χ)
    (f : Label b → Carrier B L)
    (rep : ∀ i, ∃ w : List (Carrier B L), (∀ x ∈ w, Letter B L x) ∧
       w.length = weight b i ∧ w.prod = f i) (v : List (Label b)) :
    point χ (v.map (χ ∘ f)).prod ∈
      positiveBall A ((v.map (weight b)).sum + v.length + 1) := by
  have p : point χ 1 ∈ positiveBall A 1 := by
    have e : point χ 1 ∈ Set.range A := by rw [gen]; exact Set.mem_insert _ _
    obtain ⟨i,e⟩ := e
    exact ⟨i,[],by simp,e⟩
  induction v with
  | nil => exact p
  | cons i v ih =>
    obtain ⟨w,hw,len,eq⟩ := rep i
    have pos : 0 < w.length := by rw [len]; exact Nat.succ_pos _
    have mem : ∀ x ∈ w.map (extOut χ), x ∈ Set.range A := by
      intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      rw [gen]
      exact Set.mem_insert_of_mem _ ⟨t,hw t ht,rfl⟩
    have val (l : List (Carrier B L)) : (l.map (extOut χ)).prod = extOut χ l.prod := by
      induction l with
      | nil => rfl
      | cons x l il => rw [List.map_cons,List.prod_cons,il,List.prod_cons]; rfl
    have a := from_prod (A := A) (w.map (extOut χ)) (by intro h; simp at h; subst w; simp at pos) mem
    rw [val,eq,List.length_map,len] at a
    have z := concat_ball (concat_ball p a) ih
    rw [sandwich_point,one_mul] at z
    simp only [List.map_cons,List.prod_cons,Function.comp_apply,List.sum_cons,List.length_cons]
    rw [show weight b i + (v.map (weight b)).sum + (v.length+1) + 1 =
      1 + weight b i + ((v.map (weight b)).sum + v.length + 1) by omega]
    exact z

theorem tiny_roots (u : ℕ → ℕ) : Tiny u ↔ Roots u :=
  ⟨fun h => (limsupRate_iff u).mp (rateOfTiny h), fun h => tinyOfRate ((limsupRate_iff u).mpr h)⟩

theorem positive_tiny {M : Type} [Semigroup M] (A : Fin s → M) :
    Weak (fun n => (positiveBall A n).ncard) ↔ Tiny (fun n => (positiveBall A n).ncard) := by
  simp only [positiveBall_eq,tiny_roots]
  exact weak_roots_semigroup _ A mul_assoc

theorem growth_from_ideal (I : IdealClaim) (vg : Group.IsVirtuallyNilpotent G)
    (A : Fin s → Stage χ) (gen : Set.range A = generators χ) :
    Tiny (fun n => (positiveBall A n).ncard) := by
  apply (positive_tiny A).mp
  refine I A (boxes χ) vg (printP χ) (fun x => coords χ x.val) (coords_inj χ) (coords_mul χ) ?_
  exact (positive_tiny _).mpr (quotient_tiny χ A gen)

theorem lower (A : Fin s → Stage χ) (gen : Set.range A = generators χ)
    (f : Label b → Carrier B L)
    (rep : ∀ i, ∃ w : List (Carrier B L), (∀ x ∈ w, Letter B L x) ∧
       w.length = weight b i ∧ w.prod = f i) (n : ℕ) :
    (wordBall b (χ ∘ f) n).Finite ∧
      (wordBall b (χ ∘ f) n).ncard ≤ (positiveBall A (2*n+1)).ncard := by
  have sub : point χ '' wordBall b (χ ∘ f) n ⊆ positiveBall A (2*n+1) := by
    rintro _ ⟨_,⟨v,_,l,rfl⟩,rfl⟩
    have len : v.length ≤ (v.map (weight b)).sum := by
      rw [← List.length_map (f := weight b)]
      apply List.length_le_sum_of_one_le
      intro i hi
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      exact Nat.succ_pos _
    obtain ⟨i,w,hw,e⟩ := packet χ A gen f rep v
    exact ⟨i,w,by omega,e⟩
  have fin := positiveBall_finite A (2*n+1)
  refine ⟨(fin.subset sub).of_finite_image (pin χ).injOn,?_⟩
  rw [← Set.ncard_image_of_injective _ (pin χ)]
  exact Set.ncard_le_ncard sub fin

end WG.History
namespace WG.Reservoir
open WG.History WG.Journal WG.Statement WG.Count WG.Descent
attribute [local instance] tokenMonoid
noncomputable section
def two (B : ℕ → ℕ) (i : Fin 2) : Token B := tok B [decide (i.val = 1)]

theorem pair_letter (B : ℕ → ℕ) (b : Bool) :
    tok B [b] ∈ Set.range (two B) := by
  cases b
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem readable {B : ℕ → ℕ} {n : ℕ} (w : List Bool) (ne : w ≠ []) (l : w.length ≤ n) :
    tok B w ∈ positiveBall (two B) n := by
  have val (v : List Bool) : (v.map (fun b => tok B [b])).prod = tok B v := by
    induction v with
    | nil => rfl
    | cons b v ih => rw [List.map_cons,List.prod_cons,ih]; rfl
  have v := from_prod (A := two B) (w.map (fun b => tok B [b])) (by simpa using ne) (by
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact pair_letter B b)
  rw [val,List.length_map] at v
  obtain ⟨i,p,h,e⟩ := v
  exact ⟨i,p,h.trans_le l,e⟩

theorem two_tiny (B : ℕ → ℕ) : Tiny (fun n => (positiveBall (two B) n).ncard) := by
  have sub (n : ℕ) : positiveBall (two B) n ⊆ zone B n := by
    intro x hx
    obtain ⟨w,l,h,rfl⟩ := positive_prod _ hx
    have m : w.prod ∈ zone B w.length := by
      clear l hx
      induction w with
      | nil => exact ⟨[],Nat.le_refl 0,rfl⟩
      | cons a w ih =>
        obtain ⟨i,rfl⟩ := h a (by simp)
        exact zone_mul (a := two B i) ⟨[decide (i.val = 1)],Nat.le_refl 1,rfl⟩
          (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    obtain ⟨v,(t : v.length ≤ w.length),e⟩ := m
    exact ⟨v,t.trans l,e⟩
  intro h hh
  obtain ⟨N,H⟩ := (tinyPair (slice_small B) (tinyConst 1)).1 h hh
  refine ⟨N,?_⟩
  intro n hn R hr
  have t := zone_bound B R
  exact (Set.ncard_le_ncard (sub R) t.1).trans_lt (t.2.trans_lt (H n hn R hr))

theorem capacity {B : ℕ → ℕ} {n m k : ℕ} (p : 0 < n) (q : 0 < m)
    (bound : k*m ≤ n) (step : ∀ h : ℕ, 0 < h → B h ≤ n → h ≤ m) :
    2^k ≤ (positiveBall (two B) n).ncard := by
  let F := fun b : Fin k → Bool => tok B (pack n m b)
  have adm (b : Fin k → Bool) : Allowed B (pack n m b) := by
    intro h hh le
    exact ⟨m,step h hh (by simpa [pack] using le),pack_spaced n m b⟩
  have into (b : Fin k → Bool) : F b ∈ positiveBall (two B) n := by
    apply readable
    · intro e
      have := congrArg List.length e
      simp [pack] at this
      omega
    · simp [pack]
  have inj : Function.Injective F := fun b _ e => pack_injective q bound (tok_exact (adm b) e)
  have a := Set.ncard_le_ncard_of_injOn F
    (fun b (_ : b ∈ Set.univ) => into b) inj.injOn (positiveBall_finite _ _)
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using a

/-- The particular domination needed on p. 686, for any natural-valued
root-subexponential capacity. No monotonicity is required. -/
theorem domination (f : ℕ → ℕ) (lim : Roots f) :
    ∃ B : ℕ → ℕ, let d := fun n => (positiveBall (two B) n).ncard;
      Roots d ∧ (∃ N, ∀ n ≥ N, f n < d n) ∧
      ∀ r N : ℕ, ∃ n ≥ N, n^r < d n := by
  have small := (tinyPair ((tiny_roots f).mpr lim) (tinyConst 1)).1
  obtain ⟨A,h⟩ := threshold small
  let B := fun i => A i + i*i
  refine ⟨B,(tiny_roots _).mp (two_tiny B),⟨B 1+1,?_⟩,?_⟩
  · intro n hn
    let k := (f n+1).size
    have p : 0 < k := Nat.lt_size.mpr (by simp)
    have u (i : ℕ) (hi : 0 < i) (hb : B i ≤ n) : i ≤ n/k :=
      (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm]; exact h i hi n (by unfold B at hb;omega))
    have v := capacity (B := B) (by omega : 0 < n) (u 1 (by decide) (by omega))
      (Nat.mul_div_le n k) u
    exact (Nat.lt_succ_self _).trans_le ((Nat.size_le.mp (le_refl k)).le.trans v)
  · intro r N
    obtain ⟨R,t⟩ := powDominates (2*r) 1
    let k := R+N+1
    have kp : 0 < k := Nat.succ_pos _
    have lower : k ≤ k*k := by simpa using Nat.mul_le_mul_left k kp
    have cap := capacity (B := B) (Nat.mul_pos kp kp) kp (le_refl (k*k)) (by
      intro i hi hb
      by_contra e
      have gt := Nat.mul_self_lt_mul_self (Nat.lt_of_not_ge e)
      unfold B at hb
      omega)
    refine ⟨k*k,(show N ≤ k by unfold k;omega).trans lower,?_⟩
    apply lt_of_lt_of_le _ cap
    have j := t k (by unfold k;omega)
    rw [← pow_two,← pow_mul]
    exact (Nat.pow_le_pow_left (by omega : k ≤ 1*k+1) _).trans_lt j

theorem adjoined_one (B : ℕ → ℕ) (n : ℕ) :
    zone B n = insert 1 (positiveBall (two B) n) := by
  ext x
  constructor
  · rintro ⟨w,h,rfl⟩
    by_cases e : w = []
    · subst w; exact .inl rfl
    · exact .inr (readable w e h)
  · rintro (rfl|hx)
    · exact ⟨[],Nat.zero_le _,rfl⟩
    obtain ⟨w,l,h,rfl⟩ := positive_prod _ hx
    have m : w.prod ∈ zone B w.length := by
      clear l hx
      induction w with
      | nil => exact ⟨[],Nat.le_refl 0,rfl⟩
      | cons a w ih =>
        obtain ⟨i,rfl⟩ := h a (by simp)
        exact zone_mul (a := two B i) ⟨[decide (i.val = 1)],Nat.le_refl 1,rfl⟩
          (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    obtain ⟨v,(t : v.length ≤ w.length),e⟩ := m
    exact ⟨v,t.trans l,e⟩

attribute [local instance] stageMonoid
variable {T G : Type} [Monoid T] [Group G] (χ : T → G)
def alternating : List T → Stage χ
  | [] => point χ 1
  | t::v => point χ 1 * extOut χ t * alternating v

theorem evaluate (w : List T) : alternating χ w = point χ (w.map χ).prod := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [alternating,ih,sandwich_point,one_mul,List.map_cons,List.prod_cons]

theorem psi (v w : List T) :
    alternating χ v = alternating χ w ↔ (v.map χ).prod = (w.map χ).prod := by
  rw [evaluate,evaluate,(pin χ).eq_iff]

theorem psi_mul (h : χ 1 = 1) (v w : List T) :
    alternating χ v * alternating χ w = alternating χ (v++w) := by
  rw [evaluate,evaluate,evaluate,List.map_append,List.prod_append]
  change extBox χ 1 ((v.map χ).prod * χ (1*1) * (w.map χ).prod) 1 = _
  simp [h,point]

end
end WG.Reservoir

namespace WG.Page687
open WG.History WG.Journal WG.MathBridge WG.Count WG.Descent WG.Reservoir
attribute [local instance] tokenMonoid badgeMonoid stageMonoid reesSemigroup
noncomputable section
variable {B : ℕ → ℕ} {L : ℕ}

/-- The positive ball and the shell of exact nonidentity elements in the product alphabet. -/
def ball (B : ℕ → ℕ) (L n : ℕ) : Set (Carrier B L) :=
  {x | ∃ w : List (Carrier B L), w ≠ [] ∧ (∀ a ∈ w, Letter B L a) ∧
    w.length ≤ n ∧ w.prod = x}

def pool (B : ℕ → ℕ) (L n : ℕ) : Set (Carrier B L) :=
  {x | x ≠ 1 ∧ shell B L n x}

theorem ball_sub (B : ℕ → ℕ) (L n : ℕ) : ball B L n ⊆ region B L n := by
  rintro _ ⟨w,_,h,t,rfl⟩
  exact spread t (short_word B L w h)

theorem ball_finite (B : ℕ → ℕ) (L n : ℕ) : (ball B L n).Finite :=
  ((region_bound B L).1 n).subset (ball_sub B L n)

theorem in_diff (B : ℕ → ℕ) (L n : ℕ) :
    pool B L (n+1) ⊆ ball B L (n+1) \ ball B L n := by
  rintro x ⟨_,⟨w,h,l,e⟩,low⟩
  refine ⟨⟨w,by intro a; simp [a] at l,h,l.le,e⟩,?_⟩
  rintro ⟨v,_,a,b,c⟩
  have := low v a c
  omega

theorem pool_finite (B : ℕ → ℕ) (L n : ℕ) : (pool B L (n+1)).Finite :=
  (ball_finite B L _).subset (fun _ a => (in_diff B L n a).1)

theorem pool_bound (B : ℕ → ℕ) (L n : ℕ) :
    (zone B (n+1)).ncard * (L+1) ≤ (pool B L (n+1)).ncard := by
  let w := List.replicate (n+1) false
  let F : Token B × Option (Fin L) → Carrier B L := fun q => (tok B w,q.1,some q.2)
  have inj : Function.Injective F := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    exact Prod.ext (congrArg (fun p : Carrier B L => p.2.1) h)
      (Option.some.inj (congrArg (fun p : Carrier B L => p.2.2) h))
  have im : Set.MapsTo F (zone B (n+1) ×ˢ Set.univ) (pool B L (n+1)) := by
    rintro ⟨u,z⟩ ⟨a,-⟩
    have l : w.length = n+1 := List.length_replicate
    refine ⟨?_,simultaneous (B:=B) (u:=tok B w) ⟨w,l.le,rfl⟩ a z,?_⟩
    · intro e
      have t := tok_exact (blank_ok B (n+1)) (y:=[]) (congrArg Prod.fst e)
      simp at t
    · intro v h e
      obtain ⟨t,(le : t.length ≤ v.length),eq⟩ := (short_word B L v h).1
      have x := tok_exact (blank_ok B (n+1)) (y:=t) ((congrArg Prod.fst e).symm.trans eq.symm)
      simpa [← x] using le
  have i := Set.ncard_le_ncard_of_injOn F im inj.injOn (pool_finite B L n)
  simpa [Set.ncard_prod,Set.ncard_univ,Nat.card_eq_fintype_card] using i

theorem delta (B : ℕ → ℕ) (L n : ℕ) :
    (pool B L (n+1)).ncard ≤ (ball B L (n+1)).ncard - (ball B L n).ncard := by
  have sub : ball B L n ⊆ ball B L (n+1) := by
    rintro x ⟨w,a,b,h,c⟩
    exact ⟨w,a,b,by omega,c⟩
  rw [← Set.ncard_sdiff sub (ball_finite B L n)]
  exact Set.ncard_le_ncard (in_diff B L n) (ball_finite B L _).sdiff

theorem choose_product (f : ℕ → ℕ) (inc : Monotone f) (lim : Roots f) :
    ∃ B : ℕ → ℕ, ∃ N : ℕ, 0 < N ∧
      (∀ n ≥ N, f n < (positiveBall (two B) n).ncard) ∧
      Roots (fun n => (ball B (f N) n).ncard) ∧
      ∀ n : ℕ, f (n+1) < (pool B (f N) (n+1)).ncard := by
  obtain ⟨B,_,⟨K,h⟩,_⟩ := domination f lim
  let N := K+1
  refine ⟨B,N,Nat.succ_pos _,fun n hn => h n (by unfold N at hn; omega),(tiny_roots _).mp ?_,?_⟩
  · intro k hk
    obtain ⟨M,a⟩ := (region_bound B (f N)).2 k hk
    exact ⟨M,fun n hn r le =>
      (Set.ncard_le_ncard (ball_sub _ _ _) ((region_bound _ _).1 r)).trans_lt (a n hn r le)⟩
  intro n
  apply lt_of_lt_of_le _ (pool_bound B (f N) n)
  by_cases e : n+1 ≥ N
  · have sub : positiveBall (two B) (n+1) ⊆ zone B (n+1) := by
      rw [adjoined_one]; exact Set.subset_insert _ _
    exact ((h _ (by unfold N at e;omega)).trans_le
      (Set.ncard_le_ncard sub (zone_bound _ _).1)).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have p : 0 < (zone B (n+1)).ncard :=
      (Set.ncard_pos (zone_bound _ _).1).mpr ⟨tok B [],[],by simp,rfl⟩
    exact (Nat.lt_succ_of_le (inc (by omega : n+1 ≤ N))).trans_le
      (Nat.le_mul_of_pos_left _ p)

/-- Number and complete enumeration of nonidentity elements of each exact length. -/
def sizes (B : ℕ → ℕ) (L n : ℕ) := (pool B L n).ncard
def catalog (B : ℕ → ℕ) (L n : ℕ) :
    Fin (sizes B L (n+1)) ≃ ↥(pool B L (n+1)) :=
  letI := (pool_finite B L n).fintype
  (Fintype.equivFinOfCardEq (show Fintype.card ↥(pool B L (n+1)) = sizes B L (n+1)
    from (Nat.card_eq_fintype_card).symm.trans (Nat.card_coe_set_eq _))).symm

def entry (B : ℕ → ℕ) (L : ℕ) (i : Label (sizes B L)) : Carrier B L :=
  (catalog B L i.1 i.2).val

theorem entry_spec (i : Label (sizes B L)) :
    entry B L i ≠ 1 ∧ shell B L (weight (sizes B L) i) (entry B L i) :=
  (catalog B L i.1 i.2).property

theorem entry_onto {x : Carrier B L} {n : ℕ} (hx : x ≠ 1) (h : shell B L (n+1) x) :
    ∃ i : Label (sizes B L), weight (sizes B L) i = n+1 ∧ entry B L i = x := by
  let y : pool B L (n+1) := ⟨x,hx,h⟩
  exact ⟨⟨n,(catalog B L n).symm y⟩,rfl,congrArg Subtype.val ((catalog B L n).apply_symm_apply y)⟩

theorem entry_inj (B : ℕ → ℕ) (L : ℕ) : Function.Injective (entry B L) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  obtain ⟨⟨a,ha,la,ea⟩,pa⟩ := (entry_spec (B:=B) (L:=L) ⟨n,i⟩).2
  obtain ⟨⟨b,hb,lb,eb⟩,pb⟩ := (entry_spec (B:=B) (L:=L) ⟨m,j⟩).2
  have t := pa b hb (eb.trans h.symm)
  have v := pb a ha (ea.trans h)
  simp only [weight] at t v la lb
  have eq : n = m := by omega
  subst m
  have ij : i = j := (catalog B L n).injective (Subtype.ext h)
  subst j
  rfl


theorem product_generated (B : ℕ → ℕ) (L : ℕ) (p : 0 < L) (x : Carrier B L) :
    ∃ w : List (Carrier B L), w ≠ [] ∧ (∀ a ∈ w, Letter B L a) ∧ w.prod = x := by
  obtain ⟨u,v,z⟩ := x
  have tok_rep (t : Token B) : ∃ w : List Bool, tok B w = t := Quotient.exists_rep t
  obtain ⟨w,rfl⟩ := tok_rep u
  obtain ⟨r,rfl⟩ := tok_rep v
  let m := w.length+r.length
  have gen (y : Option (Fin L)) := simultaneous (B:=B) (n:=m) (u:=tok B w) (v:=tok B r)
    ⟨w,show w.length ≤ m+1 by unfold m;omega,rfl⟩
    ⟨r,show r.length ≤ m+1 by unfold m;omega,rfl⟩ y
  cases z with
  | some y =>
    obtain ⟨l,a,h,e⟩ := gen y
    exact ⟨l,by intro E; simp [E] at h,a,e⟩
  | none =>
    let y : Fin L := ⟨0,p⟩
    obtain ⟨l,a,h,e⟩ := gen (some y)
    let t : Carrier B L := (1,1,some (some y))
    have ok : t ∈ {q | Letter B L q} :=
      ⟨⟨⟨[],by simp,rfl⟩,⟨[],by simp,rfl⟩,Set.mem_univ _⟩,Option.some_ne_none _⟩
    refine ⟨t::l,List.cons_ne_nil _ _,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ok
      · exact a b hb
    · rw [List.prod_cons,e]
      change (1*tok B w,1*tok B r, (none : Badge L)) = _
      rw [one_mul,one_mul]
      rfl

theorem full_catalog (B : ℕ → ℕ) (L : ℕ) (p : 0 < L) (x : Carrier B L) (hx : x ≠ 1) :
    ∃ i : Label (sizes B L), entry B L i = x := by
  classical
  let R := fun n => ∃ l : List (Carrier B L), (∀ a ∈ l, Letter B L a) ∧
    l.length = n ∧ l.prod = x
  obtain ⟨v,_,h,e⟩ := product_generated B L p x
  have a : ∃ n, R n := ⟨v.length,v,h,rfl,e⟩
  have sh : shell B L (Nat.find a) x := by
    refine ⟨Nat.find_spec a,fun w hw t => Nat.find_min' a ⟨w,hw,rfl,t⟩⟩
  generalize Nat.find a = k at sh
  cases k with
  | zero =>
    obtain ⟨w,_,hw,t⟩ := sh.1
    simp at hw
    subst w
    exact (hx (by simpa using t.symm)).elim
  | succ k =>
    obtain ⟨i,_,t⟩ := entry_onto hx sh
    exact ⟨i,t⟩

theorem journal_scale (b : ℕ → ℕ) (pos : ∀ i, 1 ≤ i → 0 < b i)
    (lim : Roots (fun n => ∑ i ∈ Finset.range n, b (i+1))) :
    ∃ (B : ℕ → ℕ) (N : ℕ), let L := ∑ i ∈ Finset.range N, b (i+1);
                            0 < N ∧ 0 < L ∧
                            (∀ x : Carrier B L, x ≠ 1 → ∃ i, entry B L i = x) ∧
                            Roots (fun n => (ball B L n).ncard) ∧
                            ∀ n : ℕ, (∑ i ∈ Finset.range (n+1), b (i+1)) <
                              (pool B L (n+1)).ncard ∧
                              (pool B L (n+1)).ncard ≤
                                (ball B L (n+1)).ncard - (ball B L n).ncard := by
  let f := fun n => ∑ i ∈ Finset.range n, b (i+1)
  have inc : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    simp [f,Finset.sum_range_succ]
  obtain ⟨B,N,hn,_,tiny,bound⟩ := choose_product f inc lim
  have hp : 0 < f N := lt_of_lt_of_le (show 0 < f 1 by simpa [f] using pos 1 le_rfl) (inc hn)
  exact ⟨B,N,hn,hp,full_catalog B _ hp,tiny,fun i => ⟨bound i,delta _ _ _⟩⟩

variable {b : ℕ → ℕ}
def take (le : ∀ i, b (i+1) ≤ sizes B L (i+1)) (x : Label b) : Label (sizes B L) :=
  ⟨x.1,Fin.castLE (le x.1) x.2⟩

theorem take_inj (le : ∀ i, b (i+1) ≤ sizes B L (i+1)) : Function.Injective (take le) := by
  rintro ⟨n,i⟩ ⟨m,j⟩ h
  have e : n = m := congrArg Sigma.fst h
  subst m
  have t : i.val = j.val := congrArg (fun x : Label (sizes B L) => x.2.val) h
  have := Fin.ext t
  subst j
  rfl

variable {H Q : Type} [Group H] [Group Q]
def g1set (χ : Carrier B L → Q) (n : ℕ) :=
  wordBall (sizes B L) (χ ∘ entry B L) n

theorem g1_lower (a : Label b → H) (le : ∀ i, b (i+1) ≤ sizes B L (i+1))
    (χ : Carrier B L → Q) (p : Q →* H)
    (agree : p ∘ (χ ∘ entry B L) ∘ take le = a) (n : ℕ) :
    wordBall b a n ⊆ p '' g1set χ n := by
  rintro _ ⟨w,h,t,rfl⟩
  refine ⟨_,⟨w.map (take le),by simpa using h,?_,rfl⟩,?_⟩
  · rw [List.map_map]
    exact t
  · rw [← List.prod_hom _ p,List.map_map,List.map_map,Function.comp_assoc,agree]

theorem g1_upper (χ : Carrier B L → Q) {s : ℕ} (A : Fin s → Stage χ)
    (gen : Set.range A = generators χ) (n : ℕ) :
    (g1set χ n).Finite ∧ (g1set χ n).ncard ≤ (positiveBall A (2*n+1)).ncard :=
  lower χ A gen (entry B L) (fun i => (entry_spec i).2.1) n

theorem repaired (I : IdealClaim) : SequenceClaim := by
  classical
  intro G _ nil b pos g lim
  let f := fun n => ∑ i ∈ Finset.range n, b (i+1)
  obtain ⟨B,N,_,_,_,_,bound⟩ := journal_scale b pos lim
  have le : ∀ i, b (i+1) ≤ sizes B (f N) (i+1) := by
    intro i
    apply le_trans _ (bound i).1.le
    simp [Finset.sum_range_succ]
  let a := fun i : Label b => g (i.1+1) (i.2.val+1)
  let r := entry B (f N) ∘ take le
  have inj : Function.Injective r := (entry_inj _ _).comp (take_inj le)
  let ψ := Function.extend r a (fun _ => (1:G))
  obtain ⟨Q,gQ,qnil,x,p,hx⟩ := free_step nil (fun t : {t : Carrier B (f N) // t ≠ 1} => ψ t.val)
  let χ := fun t : Carrier B (f N) => if e : t = 1 then (1:Q) else x ⟨t,e⟩
  have agree : p ∘ (χ ∘ entry B (f N)) ∘ take le = a := by
    funext i
    have ne : r i ≠ 1 := (entry_spec (take le i)).1
    change p (χ (r i)) = a i
    rw [show χ (r i) = x ⟨r i,ne⟩ from dite_eq_right ne, hx]
    exact inj.extend_apply a _ i
  obtain ⟨s,A,gen⟩ := enum_gen χ
  have vg := (virtually_iff Q).mp (nilpotentIsVirtual ((nilpotent_iff Q).mpr qnil))
  have slow := growth_from_ideal χ I vg A gen
  have upper := g1_upper χ A gen
  have sub := g1_lower a le χ p agree
  have bottom (n : ℕ) : (wordBall b a n).ncard ≤ (g1set χ n).ncard :=
    (Set.ncard_le_ncard (sub n) ((upper n).1.image p)).trans (Set.ncard_image_le (upper n).1)
  have middle : Tiny (fun n => (g1set χ n).ncard) := by
    intro h hh
    obtain ⟨N,c⟩ := slow (3*h) (by omega)
    refine ⟨N+1,?_⟩
    intro n hn R hr
    apply (upper R).2.trans_lt
    apply c n (by omega)
    rw [Nat.mul_assoc]
    have := Nat.mul_pos hh (show n > 0 by omega)
    omega
  simp only [products_eq]
  refine ⟨fun n => ((upper n).1.image p).subset (sub n),(tiny_roots _).mp ?_⟩
  intro h hh
  obtain ⟨N,c⟩ := middle h hh
  exact ⟨N,fun n hn R hr => (bottom R).trans_lt (c n hn R hr)⟩

theorem theorem52 : IdealClaim ↔ SequenceClaim :=
  ⟨repaired,WG.Route52.ideal_of_sequence⟩
end
end WG.Page687
#print axioms WG.Page687.ball_sub
#print axioms WG.Page687.ball_finite
#print axioms WG.Page687.in_diff
#print axioms WG.Page687.pool_finite
#print axioms WG.Page687.pool_bound
#print axioms WG.Page687.delta
#print axioms WG.Page687.choose_product
#print axioms WG.Page687.entry_spec
#print axioms WG.Page687.entry_onto
#print axioms WG.Page687.entry_inj
#print axioms WG.Page687.product_generated
#print axioms WG.Page687.full_catalog
#print axioms WG.Page687.journal_scale
#print axioms WG.Page687.take_inj
#print axioms WG.Page687.g1_lower
#print axioms WG.Page687.g1_upper
#print axioms WG.Page687.repaired
#print axioms WG.Page687.theorem52


namespace WG.Generated

open WG.Journal WG.History
attribute [local instance] WG.Journal.reesSemigroup

/-- The entire semigroup is generated by a nonempty finite family.
The ideal and both index sets are required to be nonempty. -/
def GeneratedIdealClaim : Prop :=
  ∀ {M X G Y : Type} [Semigroup M] [Group G] {s : ℕ}
    (A : Fin s → M) (I : TwoSided M), 0 < s →
    (∀ x : M, ∃ n, x ∈ positiveBall A n) → I.carrier.Nonempty →
    Nonempty X → Nonempty Y → Group.IsVirtuallyNilpotent G →
    ∀ (P : Y → X → Option G) (f : I.carrier → Option (X × G × Y)),
      Function.Injective f →
      (∀ a b : I.carrier, f ⟨a.val*b.val,I.absorb _ _ (.inl a.property)⟩ =
        sandwich P (f a) (f b)) →
      Weak (fun n => (positiveBall (project I ∘ A) n).ncard) →
      Weak (fun n => (positiveBall A n).ncard)

variable {M N X G Y : Type} [Semigroup M] [Semigroup N] [Group G] {s : ℕ}

theorem generated_model (A : Fin s → M) :
    ∃ (N : Type) (_ : Semigroup N) (B : Fin s → N) (u : N → M),
      Function.Injective u ∧ (∀ a b, u (a*b) = u a * u b) ∧
      u ∘ B = A ∧ (∀ y : N, ∃ n, y ∈ positiveBall B n) := by
  let S : Subsemigroup M := {
    carrier := {x | ∃ n, x ∈ positiveBall A n}
    mul_mem' := by
      rintro x y ⟨n,hx⟩ ⟨k,hy⟩
      exact ⟨n+k,concat_ball hx hy⟩ }
  let u : S → M := Subtype.val
  let B : Fin s → S := fun i => ⟨A i,1,i,[],Nat.zero_lt_succ 0,rfl⟩
  have mul (a b : S) : u (a*b) = u a * u b := rfl
  have inj : Function.Injective u := Subtype.val_injective
  refine ⟨S,inferInstance,B,u,inj,mul,rfl,?_⟩
  intro y
  obtain ⟨n,hn⟩ := y.property
  change u y ∈ positiveBall (u ∘ B) n at hn
  rw [mapped_ball u mul B n] at hn
  obtain ⟨z,hz,e⟩ := hn
  exact ⟨n,inj e ▸ hz⟩

def restriction (I : TwoSided M) (u : N → M) (mul : ∀ a b, u (a*b) = u a * u b) :
    TwoSided N where
  carrier := {x | u x ∈ I.carrier}
  absorb := by
    intro a b h
    change u (a*b) ∈ I.carrier
    rw [mul]
    exact I.absorb _ _ h

theorem restricted_quotient (I : TwoSided M) (u : N → M) (inj : Function.Injective u)
    (mul : ∀ a b, u (a*b) = u a * u b) (B : Fin s → N) (n : ℕ) :
    (positiveBall (project I ∘ (u ∘ B)) n).ncard =
    (positiveBall (project (restriction I u mul) ∘ B) n).ncard := by
  let J := restriction I u mul
  have eq (a b : N) : project J a = project J b ↔ project I (u a) = project I (u b) := by
    rw [class_eq J,class_eq I,inj.eq_iff]
    rfl
  let φ : ReesQuot J → ReesQuot I :=
    Quotient.lift (fun x => project I (u x)) (fun a b h => (eq a b).mp (Quotient.sound h))
  have inject : Function.Injective φ := by
    intro x y
    obtain ⟨a,rfl⟩ := project_surjective J x
    obtain ⟨b,rfl⟩ := project_surjective J y
    exact (eq a b).mpr
  have hom (x y) : φ (x*y) = φ x * φ y := by
    obtain ⟨a,rfl⟩ := project_surjective J x
    obtain ⟨b,rfl⟩ := project_surjective J y
    exact congrArg (project I) (mul a b)
  change (positiveBall (φ ∘ (project J ∘ B)) n).ncard = _
  rw [mapped_ball φ hom,Set.ncard_image_of_injective _ inject]

def extendP (P : Y → X → Option G) : Option Y → Option X → Option G
  | some y,some x => P y x
  | _,_ => none

def tag : Option (X × G × Y) → Option (Option X × G × Option Y) :=
  Option.map (Prod.map some (Prod.map id some))

omit [Group G] in
theorem tag_injective : Function.Injective (tag (X := X) (G := G) (Y := Y)) :=
  Option.map_injective (Function.Injective.prodMap (fun _ _ eq => Option.some.inj eq)
    (Function.Injective.prodMap Function.injective_id (fun _ _ eq => Option.some.inj eq)))

theorem tag_mul (P : Y → X → Option G) (x y : Option (X × G × Y)) :
    tag (sandwich P x y) = sandwich (extendP P) (tag x) (tag y) := by
  rcases x with _ | ⟨i,a,j⟩
  · rfl
  rcases y with _ | ⟨k,b,l⟩
  · rfl
  change tag ((P j k).map (fun t => (i,a*t*b,l))) =
    (P j k).map (fun t => (some i,a*t*b,some l))
  cases P j k <;> rfl

theorem arbitrary_of_generated (h : GeneratedIdealClaim) : IdealClaim := by
  intro M X G Y sem grp s A I vg P f inj hom slow
  obtain ⟨N,m,B,u,i,mul,rfl,gen⟩ := generated_model A
  let J := restriction I u mul
  have small : Weak (fun n => (positiveBall (project J ∘ B) n).ncard) := by
    simpa only [restricted_quotient I u i mul B] using slow
  simp only [mapped_ball u mul B,Set.ncard_image_of_injective _ i]
  by_cases nonempty : J.carrier.Nonempty
  · have pos : 0 < s := by
      obtain ⟨x,_⟩ := nonempty
      obtain ⟨n,j,_⟩ := gen x
      exact Nat.zero_lt_of_lt j.isLt
    let e : J.carrier → I.carrier := fun x => ⟨u x.val,x.property⟩
    have einj : Function.Injective e := fun _ _ eq => Subtype.ext (i (congrArg Subtype.val eq))
    refine h B J pos gen nonempty ⟨none⟩ ⟨none⟩ vg (extendP P) (tag ∘ f ∘ e)
      (tag_injective.comp (inj.comp einj)) ?_ small
    intro a b
    have prod : f (e ⟨a.val*b.val,J.absorb _ _ (.inl a.property)⟩) =
        sandwich P (f (e a)) (f (e b)) :=
      (congrArg f (Subtype.ext (mul a.val b.val))).trans (hom (e a) (e b))
    simp only [Function.comp_apply,prod,tag_mul]
  · have mono : Function.Injective (project J) := by
      intro a b eq
      exact ((class_eq J a b).mp eq).elim id (fun h => (nonempty ⟨a,h.1⟩).elim)
    simpa only [mapped_ball _ (project_mul J) B,Set.ncard_image_of_injective _ mono] using small

theorem generated_of_arbitrary (h : IdealClaim) : GeneratedIdealClaim := by
  intro M X G Y sem grp s A I _ _ _ _ _ vg
  exact h A I vg

theorem same_claim : GeneratedIdealClaim ↔ IdealClaim :=
  ⟨arbitrary_of_generated,generated_of_arbitrary⟩

theorem theorem52_generated : GeneratedIdealClaim ↔ SequenceClaim :=
  same_claim.trans WG.Page687.theorem52

end WG.Generated

#print axioms WG.Route52.prefix_sums
#print axioms WG.Route52.nil_book
#print axioms WG.Route52.virtual_paid
#print axioms WG.Route52.chain_from_sequences
#print axioms WG.Route52.ideal_from_sequences
#print axioms WG.Route52.exact_from_sequences
#print axioms WG.Route52.weak_from_sequences
#print axioms WG.Route52.ideal_of_sequence
#print axioms WG.Generated.GeneratedIdealClaim
#print axioms WG.Generated.generated_model
#print axioms WG.Generated.restriction
#print axioms WG.Generated.restricted_quotient
#print axioms WG.Generated.extendP
#print axioms WG.Generated.tag
#print axioms WG.Generated.tag_injective
#print axioms WG.Generated.tag_mul
#print axioms WG.Generated.arbitrary_of_generated
#print axioms WG.Generated.generated_of_arbitrary
#print axioms WG.Generated.same_claim
#print axioms WG.Generated.theorem52_generated
#print axioms WG.Reservoir.adjoined_one
#print axioms WG.Reservoir.evaluate
#print axioms WG.Reservoir.psi
#print axioms WG.Reservoir.psi_mul
#print axioms WG.Reservoir.readable
#print axioms WG.Reservoir.two_tiny
#print axioms WG.Reservoir.capacity
#print axioms WG.Reservoir.domination
