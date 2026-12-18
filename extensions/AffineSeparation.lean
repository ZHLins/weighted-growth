import TorsionObstruction

/- Binary words can be separated simultaneously on every prescribed finite
   test set using two affine maps with the same root of unity as slope. -/
namespace Constants
open FieldBoundary Polynomial
noncomputable section
variable {K : Type} [Field K]

/-- The first letter supplies the constant coefficient. -/
def digits (K : Type) [Field K] (w : List Bool) : K[X] :=
  w.foldr (fun b y => C (if b then 1 else 0) + X * y) 0

theorem digits_nil : digits K [] = 0 := rfl
theorem digits_cons (b : Bool) (w : List Bool) :
    digits K (b::w) = C (if b then 1 else 0) + X * digits K w := rfl

theorem digits_injective {u v : List Bool}
    (hlen : u.length = v.length) (hd : digits K u = digits K v) : u = v := by
  induction u generalizing v with
  | nil => simpa using hlen.symm
  | cons b w ih =>
    cases v with
    | nil => simp at hlen
    | cons c t =>
      have bc : b = c := by
        have eq := congrArg (Polynomial.eval 0) hd
        cases b <;> cases c <;> simp [digits_cons] at eq ⊢
      subst c
      rw [digits_cons, digits_cons] at hd
      have wt := ih (Nat.succ.inj hlen) (mul_left_cancel₀ X_ne_zero (add_left_cancel hd))
      rw [wt]

def torsionUnit (z : K) (hz : IsOfFinOrder z) : Kˣ := Units.mk0 z hz.isUnit.ne_zero

theorem unit_torsion (z : K) (hz : IsOfFinOrder z) : IsOfFinOrder (torsionUnit z hz) := by
  obtain ⟨n, hn, he⟩ := hz.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Units.ext he⟩

/-- The maps x ↦ z x and x ↦ z x + 1. -/
def letter (z : K) (hz : IsOfFinOrder z) (b : Bool) : affineTorsion K :=
  ⟨shift (if b then 1 else 0) * dil (torsionUnit z hz),
    _, _, unit_torsion z hz, rfl⟩

theorem product_formula (z : K) (hz : IsOfFinOrder z) (w : List Bool) :
    (w.map (letter z hz)).prod.val =
      shift ((digits K w).eval z) * dil ((torsionUnit z hz) ^ w.length) := by
  induction w with
  | nil => simp [digits_nil, shift_zero, dil_one]
  | cons b w ih =>
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, ih]
    change shift (if b then 1 else 0) * dil (torsionUnit z hz) * _ = _
    rw [mul_assoc, ← mul_assoc (dil _), dil_shift, List.length_cons, pow_succ',
      dil_mul, digits_cons, eval_add, eval_C, eval_mul, eval_X, shift_add]
    simp only [mul_assoc]
    rfl

theorem collision_eval {u v : List Bool} {z : K} (hz : IsOfFinOrder z)
    (he : (u.map (letter z hz)).prod = (v.map (letter z hz)).prod) :
    eval z (X ^ u.length) = eval z (X ^ v.length) ∧
      eval z (digits K u) = eval z (digits K v) := by
  have eq := congrArg Subtype.val he
  rw [product_formula, product_formula] at eq
  have hd := congrArg Matrix.GeneralLinearGroup.det eq
  rw [det_affine, det_affine] at hd
  refine ⟨?_, ?_⟩
  · rw [eval_pow, eval_pow, eval_X]
    exact congrArg Units.val hd
  · rw [hd] at eq
    have hs := mul_right_cancel eq
    simpa [shift] using congrArg (fun g : G K => g.val 0 1) hs

/-- Only finitely many torsion slopes fail to distinguish any given pair. -/
theorem collisions_finite (K : Type) [Field K] {u v : List Bool} (hne : u ≠ v) :
    Set.Finite {z : K | ∃ hz : IsOfFinOrder z,
      (u.map (letter z hz)).prod = (v.map (letter z hz)).prod} := by
  by_contra h
  have hl : (X : K[X]) ^ u.length = X ^ v.length := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ h
    rintro z ⟨hz, he⟩
    exact (collision_eval hz he).1
  have hd : digits K u = digits K v := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ h
    rintro z ⟨hz, he⟩
    exact (collision_eval hz he).2
  apply hne
  exact digits_injective (by simpa using congrArg natDegree hl) hd

theorem affine_separates (h : Set.Infinite {x : K | IsOfFinOrder x})
    {u v : List Bool} (hne : u ≠ v) :
    ∃ p : Bool → affineTorsion K, (u.map p).prod ≠ (v.map p).prod := by
  obtain ⟨z, hz, good⟩ := (h.sdiff (collisions_finite K hne)).nonempty
  exact ⟨letter z hz, fun he => good ⟨hz, he⟩⟩

/-- The same pair can distinguish every two different words in a finite
    set. The pair is allowed to depend on that set. -/
theorem finite_separation (h : Set.Infinite {x : K | IsOfFinOrder x})
    {S : Set (List Bool)} (hs : S.Finite) :
    ∃ p : Bool → affineTorsion K, Set.InjOn (fun w => (w.map p).prod) S := by
  let bad (u v : List Bool) :=
    {z : K | ∃ hz : IsOfFinOrder z, (u.map (letter z hz)).prod = (v.map (letter z hz)).prod}
  have fin : (⋃ u ∈ S, ⋃ v ∈ S \ {u}, bad u v).Finite := by
    apply hs.biUnion
    intro u _
    apply hs.sdiff.biUnion
    intro v hv
    exact collisions_finite K (fun e => hv.2 e.symm)
  obtain ⟨z, hz, good⟩ := (h.sdiff fin).nonempty
  refine ⟨letter z hz, ?_⟩
  intro u hu v hv he
  by_contra hne
  exact good (Set.mem_iUnion₂.mpr ⟨u, hu, Set.mem_iUnion₂.mpr
    ⟨v, ⟨hv, Ne.symm hne⟩, hz, he⟩⟩)

#check affine_separates
#check finite_separation
#print axioms collisions_finite
#print axioms affine_separates
#print axioms finite_separation
end
end Constants
