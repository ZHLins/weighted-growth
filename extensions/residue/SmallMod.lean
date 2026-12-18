import MachineTime
import BudgetLower
import WordCost
import Mathlib.Data.ZMod.Basic

namespace FastLaw.Residue

open Hom (Mat)
open TM (Case)
open WG.Height (numerator)

variable {d h : ℕ}

/-- Reduction is a ring homomorphism also for composite moduli. -/
def reduce (m : ℕ) : Mat ℤ d →+* Mat (ZMod m) d :=
  (Int.castRingHom (ZMod m)).mapMatrix

theorem reduce_apply (m : ℕ) (X : Mat ℤ d) (r c : Fin d) :
    reduce m X r c = (X r c : ZMod m) := rfl

theorem small_mod {X Y : Mat ℤ d} (hx : ∀ r c, (X r c).natAbs ≤ 2^h)
    (hy : ∀ r c, (Y r c).natAbs ≤ 2^h) (hne : X ≠ Y) :
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ 2*(h+2) ∧ reduce m X ≠ reduce m Y := by
  by_contra! equal
  apply hne
  ext r c
  have dvd : B (h+2) ∣ (Y r c - X r c).natAbs := by
    apply Finset.lcm_dvd
    intro m hm
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    change m ∣ _
    by_cases hm1 : m = 1
    · rw [hm1]
      exact one_dvd _
    have eq : (X r c : ZMod m) = (Y r c : ZMod m) :=
      congrArg (fun M : Mat (ZMod m) d => M r c) (equal m (by omega) hi)
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  by_contra ne
  have pos : 0 < (Y r c - X r c).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have lower := (B_lower (h+2)).trans (Nat.le_of_dvd pos dvd)
  rw [pow_add] at lower
  have hx' := hx r c
  have hy' := hy r c
  have hp : 0 < (2:ℕ)^h := by positivity
  omega

def limit (i : Case) : ℕ := 2*(2^(24*i.d^3)*(i.bits.length+1)+2)

/-- Reduce the cleared generators, without attempting division in the quotient ring. -/
def gen (i : Case) (m : ℕ) (j : Fin i.a) : Mat (ZMod m) i.d :=
  reduce m (numerator (i.A j))

def value {m : ℕ} (w : List Bool) (X Y : Mat (ZMod m) d) : Mat (ZMod m) d :=
  (w.map (fun b => if b then Y else X)).prod

def bad (i : Case) (m : ℕ) (X Y : Mat (ZMod m) i.d) : Prop :=
  value (pair i.d).1 X Y ≠ value (pair i.d).2 X Y

theorem reduce_word (i : Case) (m : ℕ) (u : List (Fin i.a)) :
    reduce m (integerWord i.A u) = (u.map (gen i m)).prod := by
  rw [integerWord, map_list_prod, List.map_map]
  rfl

theorem reduce_value (m : ℕ) (w : List Bool) (X Y : Mat ℤ d) :
    reduce m (integerValue w X Y) = value w (reduce m X) (reduce m Y) := by
  rw [integerValue, map_list_prod, List.map_map, value]
  simp only [Function.comp_def, apply_ite (reduce m)]

/-- A modular disagreement is sound for words of any length. -/
theorem sound (i : Case) (u v : List (Fin i.a)) (m : ℕ)
    (h : bad i m (u.map (gen i m)).prod (v.map (gen i m)).prod) :
    integerPairTest i.A u v = false := by
  rw [integerPairTest, decide_eq_false_iff_not]
  intro eq
  have hr := congrArg (reduce m) eq
  rw [reduce_value, reduce_value, reduce_word, reduce_word] at hr
  exact h hr

theorem pair_iff (i : Case) (u v : List (Fin i.a))
    (hu : u.length ≤ N i.d + 1) (hv : v.length ≤ N i.d + 1) :
    integerPairTest i.A u v = false ↔
    ∃ m : ℕ, 2 ≤ m ∧ m ≤ limit i ∧ bad i m (u.map (gen i m)).prod (v.map (gen i m)).prod := by
  have safe : evalSafe i.A u v (2^(24*i.d^3)*(i.bits.length+1)) :=
    eval_safe i.A i.hd (canonical_bits i.A).2 u v hu hv
  have height (X : Mat ℤ i.d) (hX : evalRange i.A u v X) (r c : Fin i.d) :
      (X r c).natAbs ≤ 2^(2^(24*i.d^3)*(i.bits.length+1)) :=
    (Nat.size_le.mp (Nat.le_of_succ_le (safe.1 X hX r c))).le
  obtain ⟨left, right⟩ := pair_in_range i.A u v
  constructor
  · rw [integerPairTest, decide_eq_false_iff_not]
    intro hne
    obtain ⟨m, lo, hi, neq⟩ := small_mod (height _ left) (height _ right) hne
    refine ⟨m, lo, hi, ?_⟩
    rw [reduce_value, reduce_value, reduce_word, reduce_word] at neq
    exact neq
  · rintro ⟨m, _, _, neq⟩
    exact sound i u v m neq

#print axioms reduce_apply
#print axioms small_mod
#print axioms reduce_word
#print axioms reduce_value
#print axioms sound
#print axioms pair_iff

end FastLaw.Residue
