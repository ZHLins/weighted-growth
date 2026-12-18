import ProjectiveCut
import Silent

namespace FastLaw.TM.Projective
open FastLaw.Hom Module
noncomputable section
variable {a d r : ℕ}
abbrev State (d r : ℕ) := Fin r → Fin d → Fin r → Fin r → ℚ

variable (A : Fin a → Mat ℚ d) (G : Fin a → Mat ℚ r)
  (R : Matrix (Fin r) (Fin d) ℚ) (C : Matrix (Fin d) (Fin r) ℚ) (H : Mat ℚ r)

def state (w : List (Fin a)) : State d r :=
  fun i p k q => (R * (w.map A).prod) i p * (H * (w.map G).prod) k q

def step (j : Fin a) : Module.End ℚ (State d r) where
  toFun X i p k q := ∑ b, ∑ l, X i b k l * A j b p * G j l q
  map_add' X Y := by
    funext i p k q
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    funext i p k q
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem orbit (w : List (Fin a)) :
    Stable.action (step A G) w (state A G R H []) = state A G R H w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w j ih =>
    rw [Stable.action_append, LinearMap.comp_apply, ih]
    change step A G j (state A G R H w) = _
    funext i p k q
    simp only [step, LinearMap.coe_mk, AddHom.coe_mk, state, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, ← Matrix.mul_assoc]
    conv_rhs =>
      lhs
      rw [Matrix.mul_apply]
    conv_rhs =>
      rhs
      rw [Matrix.mul_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro l _
    ring

def readout (i j k q : Fin r) : State d r →ₗ[ℚ] ℚ where
  toFun X := (∑ p, X i p k q * C p j) - (∑ p, X k p i j * C p q)
  map_add' X Y := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c X := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sub, Finset.mul_sum]

def Wedge (F Y : Mat ℚ r) : Prop := ∀ i j k q, F i j * Y k q = F k q * Y i j

theorem reads (w : List (Fin a)) :
    Wedge (R * (w.map A).prod * C) (H * (w.map G).prod) ↔
    ∀ i j k q, readout C i j k q (Stable.action (step A G) w (state A G R H [])) = 0 := by
  rw [orbit]
  have out (i j k q : Fin r) : (R * (w.map A).prod * C) i j * (H * (w.map G).prod) k q =
      ∑ p, state A G R H w i p k q * C p j := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    unfold state
    ring
  simp only [Wedge, out, readout, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_zero]

theorem test (short : ∀ w : List (Fin a), w.length ≤ finrank ℚ (State d r) →
    Wedge (R * (w.map A).prod * C) (H * (w.map G).prod))
    (w : List (Fin a)) : Wedge (R * (w.map A).prod * C) (H * (w.map G).prod) := by
  apply (reads A G R C H w).mpr
  intro i j k q
  let D := readout C i j k q
  have hx : state A G R H [] ∈ Stable.cut (step A G) D (finrank ℚ (State d r)) :=
    (Stable.mem_cut _ _).mpr fun v hv => (reads A G R C H v).mp (short v hv) i j k q
  rw [← Stable.finite] at hx
  exact (Stable.mem_silent _ _).mp hx w

theorem proportional {F Y : Mat ℚ r} (ny : Y ≠ 0) (h : Wedge F Y) :
    ∃ c : ℚ, F = c • Y := by
  have nz : ∃ k q, Y k q ≠ 0 := by
    by_contra! e
    exact ny (by ext k q; exact e k q)
  obtain ⟨k,q,n⟩ := nz
  refine ⟨F k q / Y k q, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff n]
  exact h i j k q

theorem certify (S : Subsemigroup (Mat ℚ r)) (g : ∀ i, G i ∈ S) (h : H ∈ S)
    (nf : ∀ p, (∀ b : Bool, p b ∈ S) → ¬LocalCut.FreePair p)
    (ny : ∀ w : List (Fin a), H * (w.map G).prod ≠ 0)
    (short : ∀ w : List (Fin a), w.length ≤ finrank ℚ (State d r) →
      Wedge (R * (w.map A).prod * C) (H * (w.map G).prod))
    (w : Bool → List (Fin a)) : ¬LocalCut.FreePair (fun b => R * ((w b).map A).prod * C) :=
  exclude (fun v => R * (v.map A).prod * C) G H S g h nf
    (fun v => proportional (ny v) (test A G R C H short v)) w

#print axioms test
#print axioms certify
end
end FastLaw.TM.Projective
