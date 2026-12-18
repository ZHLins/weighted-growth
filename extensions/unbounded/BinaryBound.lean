import InfiniteBound
import BinaryAction

namespace InfiniteGrowth
open WG.Public WG.Journal

theorem good_two {a b : Fin 4} (h : a ≠ b) : Good [a,b] := by
  intro u x v hx e
  have len := congrArg List.length e
  simp only [List.length_cons, List.length_nil, List.length_append] at len
  have pos := List.length_pos_of_ne_nil hx
  have hu : u = [] := List.length_eq_zero_iff.mp (by omega)
  have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
  cases x with
  | nil => contradiction
  | cons c x =>
    rw [List.length_cons] at len
    have he : x = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hu, hv, he] at e
    exact h (e.1.trans e.2.symm)

variable (K : Type) [Field K]

theorem binary_infinite : ¬ FiniteDimensional K (BinarySpace K) := by
  intro h
  exact infinite_space K (FiniteDimensional.of_surjective
    (LinearMap.fst K (Space K) (Fin 2 → Space K)) (fun y => ⟨(y,0),rfl⟩))

/-- In this representation the exponent five is attained by a generator.
An input in the pending-bit component survives four copies of bit zero. -/
theorem binary_fourth_ne : (binary K 0)^4 ≠ 0 := by
  let a := bitPair (1,0)
  let b := bitPair (0,0)
  have hg : Good [a,b] := good_two (fun e =>
    (by decide : ((1,0) : Fin 2 × Fin 2) ≠ (0,0)) (bitPair.injective e))
  let y : Space K := Finsupp.single [a,b] 1
  let x : BinarySpace K := (0,fun _ => y)
  have eval : (((binary K 0)^4) x).2 1 = ([a,b].map (localFamily K)).prod y := by
    simp only [pow_succ', pow_zero, mul_one, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_apply_eq_comp, binary_side, binary_root]
    rfl
  have hit := local_word_empty K hg y
  rw [← eval] at hit
  intro hz
  rw [hz] at hit
  simp [y] at hit

theorem binary_growth (n : ℕ) (hn : 2 ≤ n) :
    2^(n/2) ≤ (ball (binary K) n).ncard := by
  obtain ⟨S,hS,hs,inj⟩ := binary_many K n hn
  exact hS.trans (word_bound (binary K) S hs inj)

/-- Two operators suffice over every field. Each positive product has
fifth power zero and the positive-product balls grow exponentially. -/
theorem binary_counterexample :
    ¬ FiniteDimensional K (BinarySpace K) ∧
    (∀ x : BinarySpace K, ∃ N : ℕ, ∀ w : List (Fin 2), N ≤ w.length →
      (w.map (binary K)).prod x = 0) ∧
    (∀ w : List (Fin 2), w ≠ [] → (w.map (binary K)).prod ^ 5 = 0) ∧
    Law (binary K) ∧ ¬ Free (binary K) ∧
    (∀ n : ℕ, 2 ≤ n → 2^(n/2) ≤ (ball (binary K) n).ncard) ∧
    ¬ Weak (fun n => (ball (binary K) n).ncard) ∧
    ¬ Roots (fun n => (ball (binary K) n).ncard) := by
  obtain ⟨law,nf⟩ := power_law (binary K) (by decide : 0 < 5) (binary_fifth K)
  have fast := not_weak (g := fun n => (ball (binary K) n).ncard) (binary_growth K)
  exact ⟨binary_infinite K, binary_local K, binary_fifth K, law, nf,
    binary_growth K, fast, fun h => fast (roots_weak h)⟩

#check binary_counterexample
#print axioms good_two
#print axioms binary_infinite
#print axioms binary_fourth_ne
#print axioms binary_growth
#print axioms binary_counterexample

end InfiniteGrowth
