import TowerMoves
import RecoverValue
import JordanRead

namespace LawBound
open Polynomial
noncomputable section

variable {U V : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {n : ℕ}

namespace Tower
variable (a : U) (b : V) (e : Module.Basis ι ℚ V)

/-- Each basis coordinate defines a separate rational shear. -/
def sample (r : ℕ) (w : List Bool) (i : ι) : (Fin r → U) × V :=
  (w.map (tower r a b (bridge U e i))).prod (0,1)

omit [Fintype ι] in
theorem lower (r : ℕ) (w : List Bool) (i : ι) :
    (sample a b e r w i).2 = (b⁻¹) ^ w.count true := by
  induction w with
  | nil => simp [sample]
  | cons c w ih =>
    unfold sample at *
    cases c
    · simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, tower_false, ih,
        List.count_cons_of_ne (by decide : false ≠ true)]
    · simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, tower_true, ih,
        List.count_cons_self, pow_succ']

def observation (w : List Bool) (j : Fin n) : ℂ :=
  ∑ i, ((sample a b e n w i).1 j : ℂ) * (e i : ℂ)

theorem observation_false (w : List Bool) (j : Fin n) :
    observation a b e (false :: w) j =
      (if j.val = 0 then (b:ℂ)⁻¹ ^ w.count true else 0) + observation a b e w j := by
  have hs (i : ι) : (sample a b e n (false :: w) i).1 j =
      (if j.val = 0 then bridge U e i ((b⁻¹) ^ w.count true) else 0) +
        (sample a b e n w i).1 j := by
    rw [← lower a b e n w i]
    simp only [sample, List.map_cons, List.prod_cons, mul_apply_eq_comp, tower_false]
  by_cases hj : j.val = 0 <;>
    simp [observation, hs, hj, add_mul, Finset.sum_add_distrib, reconstruct]

theorem observation_true (w : List Bool) (j : Fin n) :
    observation a b e (true :: w) j =
      (a:ℂ) * observation a b e w j +
        (if j.val = 0 then 0 else observation (n := n) a b e w ⟨j.val - 1, by omega⟩) := by
  by_cases hj : j.val = 0 <;>
    simp [observation, sample, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      tower_true, hj, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

theorem successor {A B x y z t : ℂ} {j k : ℕ}
    (h : x * B ^ j = B ^ k * z) (hs : y * B ^ (j + 1) = B ^ k * t) :
    (x + A * B * y) * B ^ (j + 1) = B ^ (k + 1) * (A * t + z) := by
  calc
    _ = B * (x * B ^ j) + A * B * (y * B ^ (j + 1)) := by rw [pow_succ]; ring
    _ = _ := by rw [h, hs, pow_succ]; ring

/-- The j-th observation, rescaled to give the j-th coefficient at a*b.
Writing both scales as nonnegative powers also covers j larger than the degree. -/
theorem read (hb : b ≠ 0) (w : List Bool) (j : Fin n) :
    ((runs w).comp (X + C ((a:ℂ) * (b:ℂ)))).coeff j.val * (b:ℂ) ^ j.val =
      (b:ℂ) ^ w.count true * observation a b e w j := by
  induction w generalizing j with
  | nil => simp [runs_nil, observation, sample]
  | cons c w ih =>
    cases c
    · rw [runs_false, add_comp, one_comp, coeff_add, coeff_one, add_mul, ih,
        List.count_cons_of_ne (by decide : false ≠ true), observation_false, mul_add]
      by_cases hj : j.val = 0
      · have hn : (b:ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
        rw [ite_eq_left hj, ite_eq_left hj, ← mul_pow, mul_inv_cancel₀ hn, one_pow,
          hj, pow_zero, one_mul]
      · simp [hj]
    · rw [runs_true, mul_comp, X_comp, add_mul, coeff_add, coeff_C_mul,
        List.count_cons_self, observation_true]
      rcases j with ⟨_ | j,hj⟩
      · have h := ih ⟨0,hj⟩
        simp only [pow_zero, mul_one] at h
        rw [h]
        simp [pow_succ]
        ring
      · simp only [coeff_X_mul, Nat.succ_ne_zero, ite_false,
          Nat.add_sub_cancel]
        exact successor (ih ⟨j,by omega⟩) (ih ⟨j+1,hj⟩)

end Tower

/-- Equality of all rational block tests forces divisibility at the product
of the two diagonal parameters, to the full length of the Jordan block. -/
theorem tower_dvd {u v : List Bool} (h : u.count true = v.count true)
    (a : U) (b : V) (hb : b ≠ 0) (e : Module.Basis ι ℚ V)
    (eq : ∀ i, (u.map (tower n a b (bridge U e i))).prod =
      (v.map (tower n a b (bridge U e i))).prod) :
    (X - C ((a:ℂ) * (b:ℂ))) ^ n ∣ runs u - runs v := by
  rw [X_sub_C_pow_dvd_iff, sub_comp, X_pow_dvd_iff]
  intro j hj
  rw [coeff_sub, sub_eq_zero]
  have hn : (b:ℂ) ≠ 0 := fun h => hb (Subtype.ext h)
  apply mul_right_cancel₀ (pow_ne_zero j hn)
  rw [Tower.read a b e hb u ⟨j,hj⟩, Tower.read a b e hb v ⟨j,hj⟩, h]
  simp only [Tower.observation, Tower.sample, eq]

#check tower_dvd
#print axioms Tower.lower
#print axioms Tower.observation_false
#print axioms Tower.observation_true
#print axioms Tower.successor
#print axioms Tower.read
#print axioms tower_dvd

end
end LawBound
