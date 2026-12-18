import SharpPower

namespace FastLaw
open Polynomial
variable {E : Type} [Field E] [Algebra ℚ E] [Normal ℚ E]
variable {P : ℚ[X]} {y r : E} {n : ℕ}

theorem orbit_eq_roots (hp : Irreducible P) (hy : aeval y P = 0) :
    orb y = P.rootSet E := by
  ext z
  rw [mem_rootSet_of_ne hp.ne_zero]
  constructor
  · rintro ⟨g,rfl⟩
    rw [aeval_algHom_apply,hy,map_zero]
  · intro hz
    exact minpoly.exists_algEquiv_of_root' (x:=z) (y:=y) (K:=ℚ)
      ⟨P,hp.ne_zero,hy⟩ (by rw [← minpoly.eq_of_irreducible hp hy,map_mul,hz,zero_mul])

omit [Normal ℚ E] in
/-- Under the automorphism sending y to r*y and fixing r, the entire
Galois orbit of y is stable under scalar multiplication by r. -/
theorem scale_orbit (hn : 0 < n) (hr : IsPrimitiveRoot r n)
    (g : E ≃ₐ[ℚ] E) (gy : g y = r * y) (gr : g r = r) :
    ∀ z ∈ orb y, r * z ∈ orb y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have action (j : ℕ) : (g^j) y = r^j * y := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ j ih => rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,gr,gy,pow_succ,mul_assoc]
  rintro _ ⟨h,rfl⟩
  have unit : (h.symm r)^n = 1 := by rw [← map_pow,hr.pow_eq_one,map_one]
  obtain ⟨j,_,eq⟩ := hr.eq_pow_of_pow_eq_one unit
  refine ⟨h*g^j,?_⟩
  change (h*g^j) y = r * h y
  rw [AlgEquiv.mul_apply,action,eq,map_mul,AlgEquiv.apply_symm_apply]

variable [IsAlgClosed E]

omit [Normal ℚ E] in
/-- In characteristic zero the irreducible polynomial has degree many
distinct roots. After scaling them, cancellation of leading coefficients
forces the two polynomials to agree. -/
theorem scaling_fixed (hp : Irreducible P) (nr : r ≠ 0)
    (stable : ∀ z ∈ P.rootSet E, r * z ∈ P.rootSet E) :
    (P.map (algebraMap ℚ E)).scaleRoots r = P.map (algebraMap ℚ E) := by
  let Q := P.map (algebraMap ℚ E)
  have q0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℚ E).injective).mpr hp.ne_zero
  let D := Q.scaleRoots r - Q
  apply eq_of_sub_eq_zero
  by_contra d0
  have small : D.natDegree < P.natDegree := by
    have lt : D.degree < Q.degree := degree_sub_lt_right (degree_scaleRoots Q) q0
      (leadingCoeff_scaleRoots Q r)
    exact (natDegree_lt_natDegree d0 lt).trans_eq (natDegree_map _)
  have hit : Set.MapsTo (fun z => r * z) (P.rootSet E) (D.rootSet E) := by
    intro z hz
    have a := (mem_rootSet_of_ne hp.ne_zero).mp hz
    have b := (mem_rootSet_of_ne hp.ne_zero).mp (stable z hz)
    apply (mem_rootSet_of_ne d0).mpr
    change eval (r*z) D = 0
    unfold D
    rw [eval_sub,scaleRoots_eval_mul]
    unfold Q
    rw [eval_map_algebraMap,eval_map_algebraMap,a,b,mul_zero,sub_zero]
  have bound := Set.ncard_le_ncard_of_injOn (fun z => r*z) hit
    (fun _ _ _ _ h => mul_left_cancel₀ nr h) (D.rootSet_finite E)
  have count : (P.rootSet E).ncard = P.natDegree := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact card_rootSet_eq_natDegree hp.separable (IsAlgClosed.splits _)
  rw [count] at bound
  exact (not_le.mpr small) (bound.trans (D.ncard_rootSet_le E))

theorem scaling_support (hp : Irreducible P) (hy : aeval y P = 0) (yn : y ≠ 0)
    (hn : 0 < n) (hr : IsPrimitiveRoot r n) (g : E ≃ₐ[ℚ] E)
    (gy : g y = r * y) (gr : g r = r) : ∀ i ∈ P.support, n ∣ i := by
  have eq := orbit_eq_roots hp hy
  have stable := scale_orbit hn hr g gy gr
  rw [eq] at stable
  have scaled := scaling_fixed hp (hr.ne_zero hn.ne') stable
  let Q := P.map (algebraMap ℚ E)
  have dvd (i : ℕ) (hi : Q.coeff i ≠ 0) : n ∣ (Q.natDegree - i) := by
    have c : (Q.scaleRoots r).coeff i = Q.coeff i :=
      congrArg (fun f : E[X] => f.coeff i) scaled
    rw [coeff_scaleRoots] at c
    exact hr.dvd_of_pow_eq_one _ (mul_left_cancel₀ hi (c.trans (mul_one _).symm))
  have nz : Q.coeff 0 ≠ 0 := by
    intro h
    have m : (0:E) ∈ orb y := by
      rw [eq,mem_rootSet_of_ne hp.ne_zero]
      rw [← coeff_zero_eq_aeval_zero']
      simpa only [Q,coeff_map] using h
    obtain ⟨f,hf⟩ := m
    exact yn ((map_eq_zero_iff f f.injective).mp hf)
  have nd : n ∣ Q.natDegree := dvd 0 nz
  intro i hi
  have ci : Q.coeff i ≠ 0 := by
    rw [show Q = P.map (algebraMap ℚ E) from rfl,coeff_map]
    exact (_root_.map_ne_zero _).mpr (mem_support_iff.mp hi)
  have le : i ≤ Q.natDegree := le_natDegree_of_ne_zero ci
  have diff := Nat.dvd_sub nd (dvd i ci)
  rwa [Nat.sub_sub_self le] at diff

#check orbit_eq_roots
#check scaling_support
#print axioms orbit_eq_roots
#print axioms scale_orbit
#print axioms scaling_fixed
#print axioms scaling_support
end FastLaw
