import SizeFloor

namespace FastLaw.TM

/-- The instance with a single zero matrix as its entire generating list. -/
def zeroCase (d : ℕ) (hd : 0 < d) : Case := ⟨d,1,hd,Nat.one_pos,fun _ => 0⟩


theorem zero_length (d : ℕ) (hd : 0 < d) :
    (zeroCase d hd).bits.length = 10*d^2 + 2*d.size + 6 := by
  let A : Fin 1 → Hom.Mat ℚ d := fun _ => 0
  have sum : WG.Guard.totalSize A = d*d := by
    change (∑ _ : Fin 1, ∑ _ : Fin d, ∑ _ : Fin d, ((0 : ℚ).num.natAbs.size +
      (0 : ℚ).den.size)) = d*d
    rw [show (0 : ℚ).num.natAbs.size + (0 : ℚ).den.size = 1 from rfl]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_one,Nat.one_mul]
  change (WG.EndToEnd.inputBits d (WG.MachineC.input A)).length = _
  rw [WG.Guard.total_exact,sum]
  ring

theorem zero_size (d : ℕ) (hd : 0 < d) :
    (zeroCase d hd).bits.length ≤ 20*d^2 := by
  rw [zero_length]
  have h : d.size ≤ d := Nat.size_le.mpr Nat.lt_two_pow_self
  have p : d ≤ d^2 := Nat.le_self_pow (by decide) _
  omega

theorem zero_no_free (d : ℕ) (hd : 0 < d) : ¬ WG.Public.Free (zeroCase d hd).A := by
  let A : Fin 1 → Hom.Mat ℚ d := fun _ => 0
  change ¬ WG.Public.Free A
  let Z : Subsemigroup (Hom.Mat ℚ d) :=
    { carrier := {0}
      mul_mem' := by
        intro x y ex _
        change x = 0 at ex
        change x*y = 0
        rw [ex,zero_mul] }
  have sub : Subsemigroup.closure (Set.range A) ≤ Z := by
    apply Subsemigroup.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact rfl
  rintro ⟨p,hp,free⟩
  have z (t : Bool) : p t = 0 := sub (hp t)
  have e := free [false] [true] (by decide) (by decide) (by simp only [List.map_cons,
    List.map_nil,z])
  exact (by decide : [false] ≠ [true]) e

theorem zero_slow (d : ℕ) (hd : 0 < d) : Slow (zeroCase d hd).A :=
  (WG.Public.matrix (zeroCase d hd).A hd Nat.one_pos).1.mpr (zero_no_free d hd)

theorem zero_answer (d : ℕ) (hd : 0 < d) : Hom.answer (zeroCase d hd).A = true :=
  (Hom.homogeneous (zeroCase d hd).A hd Nat.one_pos).1.mpr (zero_slow d hd)

private theorem packet_bound (d : ℕ) (hd : 0 < d) :
    (zeroCase d hd).bits.length+1 ≤ 2^(7*d) := by
  have s := zero_size d hd
  have p := pow_pos hd 2
  calc
    _ ≤ 2^5 * d^2 := by omega
    _ ≤ 2^5 * (2^d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- This is a growth estimate for the selected precision parameter. It
makes no lower-bound claim for other algorithms deciding the predicate. -/
theorem zero_precision_large (d : ℕ) (hd : 0 < d) (c K : ℕ)
    (hc : c.size ≤ d^3) (hk : K ≤ d^2) :
    c*((zeroCase d hd).bits.length+1)^K < (zeroCase d hd).precision := by
  have cube := pow_pos hd 3
  have le : c ≤ 2^(d^3) :=
    (Nat.lt_size_self c).le.trans (Nat.pow_le_pow_right (by decide) hc)
  have steps : 7*d*K ≤ 7*d^3 := by
    apply (Nat.mul_le_mul_left (7*d) hk).trans
    rw [mul_assoc,← pow_succ']
  calc
    _ ≤ 2^(d^3) * (2^(7*d))^K :=
      Nat.mul_le_mul le (Nat.pow_le_pow_left (packet_bound d hd) K)
    _ < 2^(40*d^3) := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ (zeroCase d hd).precision :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos (zeroCase d hd).magnitude)

theorem zero_precision_threshold (c K d : ℕ) (hd : 0 < d) (h : max c.size K ≤ d) :
    c*((zeroCase d hd).bits.length+1)^K < (zeroCase d hd).precision :=
  zero_precision_large d hd c K
    (((le_max_left _ _).trans h).trans (Nat.le_self_pow (by decide) _))
    (((le_max_right _ _).trans h).trans (Nat.le_self_pow (by decide) _))

theorem zero_precision_eventually (c K : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ hd : 0 < d,
      c*((zeroCase d hd).bits.length+1)^K < (zeroCase d hd).precision :=
  ⟨max c.size K, fun d h hd => zero_precision_threshold c K d hd h⟩

#print axioms zero_length
#print axioms zero_size
#print axioms zero_no_free
#print axioms zero_slow
#print axioms zero_answer
#print axioms zero_precision_large
#print axioms zero_precision_threshold
#print axioms zero_precision_eventually
end FastLaw.TM
