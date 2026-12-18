import InputFields
import MatrixCode

namespace FastLaw.TM

open WG.Tape WG.Gen WG.Height
open WG.Bin (val)

private def earlier {n : ℕ} (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val < r)

private theorem earlier_next {n : ℕ} (j : Fin n) :
    earlier (j.val+1) = insert j (earlier j.val) := by
  ext i
  simp only [earlier,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.ext_iff]
  omega

variable {ι : Type} {b n w : ι → ℕ} {x : ι → Bits}

/-- Accumulation in the ring modulo 2^w. Only the use of the resulting
denominator in integer division will require an exact size bound. -/
theorem F.fixedProduct {f : (i : ι) → Fin (n i) → ℕ}
    (count : F b x (fun i => un (n i))) (cw : F b x (fun i => un (w i)))
    (cell : ∀ {κ : Type} (j : κ → ι) (k : (a : κ) → Fin (n (j a))) {u : κ → Bits},
      F (fun a => b (j a)) u (fun a => x (j a)) →
      F (fun a => b (j a)) u (fun a => un (k a).val) →
      F (fun a => b (j a)) u (fun a => fixed (w (j a)) (f (j a) (k a)))) :
    F b x (fun i => fixed (w i) (∏ j, f i j)) := by
  let code := fun i r => fixed (w i) (∏ j ∈ earlier r, f i j)
  have start : F b x (fun i => code i 0) := by
    refine (cw.zconst 1).zabs.congr fun i => ?_
    simp [code,earlier]
  have bounded : Fits (subB b n) (fun j => code j.val.1 j.val.2) :=
    Small.mono (cw.dst.number.sub (fun j : Ix n => j.val.1))
      (fun _ => (fixed_length _ _).le)
  have finish : F b x (fun i => code i (n i)) := by
    refine count.scan (s:=code) start bounded ?_
    intro κ j r u lt env idx state
    let k := fun i => (⟨r i,lt i⟩ : Fin (n (j i)))
    have v := cell j k env idx
    refine (state.binaryProd v).congr fun i => ?_
    have ins : earlier (r i + 1) = insert (k i) (earlier (r i)) := earlier_next (k i)
    have outside : k i ∉ earlier (r i) := by simp [earlier,k]
    unfold code
    rw [fixed_length,fixed_val,fixed_val,ins,Finset.prod_insert outside,mul_comm (f (j i) (k i)),
      ← fixed_mod (w (j i)) (_ * _),← Nat.mul_mod,fixed_mod]
  refine finish.congr fun i => ?_
  have all : earlier (n:=n i) (n i) = Finset.univ := by
    ext k
    simp [earlier]
  unfold code
  rw [all]

theorem F.gather {α : ι → Type} {e : (i : ι) → α i → Bits}
    {f : (i : ι) → Fin (n i) → α i} (count : F b x (fun i => un (n i)))
    (build : ∀ {κ : Type} (j : κ → ι) (k : (p : κ) → Fin (n (j p))) {u : κ → Bits},
      F (fun i => b (j i)) u (fun i => x (j i)) →
      F (fun i => b (j i)) u (fun i => un (k i).val) →
      F (fun i => b (j i)) u (fun i => e (j i) (f (j i) (k i)))) :
    F b x (fun i => vec (e i) (List.ofFn (f i))) := by
  let S := Σ i : ι, Fin (n i)
  have size := (count.dst.number.sub (fun j : S => j.1)).mono
    (s:=fun j => j.2.val) (fun j => j.2.isLt.le)
  have env := F.refl ((count.src.sub (fun j : S => j.1)).duo size.unary)
  exact count.ofFn (s:=e) (f:=f) (build (fun j : S => j.1) (fun j => j.2) env.fst env.snd)

namespace Case

variable {j : ι → Case} {k : (i : ι) → Fin (j i).a}

theorem readDenominator (input : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).credit) x (fun i => un (w i)))
    (idx : F (fun i => (j i).credit) x (fun i => un (k i).val)) :
    F (fun i => (j i).credit) x (fun i => fixed (w i) (denominator ((j i).A (k i)))) := by
  have dim := dimBits.weaken j input
  change F (fun i => (j i).credit) x (fun i =>
    fixed (w i) (∏ t : Fin (j i).d × Fin (j i).d, ((j i).A (k i) t.1 t.2).den))
  simp only [Fintype.prod_prod_type]
  refine dim.fixedProduct cw ?_
  intro κ g p v env r
  refine (dim.weaken g env).fixedProduct (cw.weaken g env) ?_
  intro ν h q u e c
  exact (readEntry (j:=fun i => j (g (h i))) (k:=fun i => k (g (h i)))
    (p:=fun i => p (h i)) (q:=q) ((input.weaken g env).weaken h e)
    ((cw.weaken g env).weaken h e) ((idx.weaken g env).weaken h e)
    (r.weaken h e) c).2

theorem field_bounds (i : Case) {w : ℕ} (h : i.magnitude ≤ w)
    (u : Fin i.a) (p q : Fin i.d) :
    denominator (i.A u) < 2^w ∧ (i.A u p q).den < 2^w ∧ (i.A u p q).num.natAbs < 2^w := by
  have hb : InputBits (i.A u) i.bits.length := (canonical_bits i.A).2 u
  have hw : i.bits.length*(i.d*i.d+1) < w := h
  have le : i.bits.length ≤ w :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw.le
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact ⟨(clearInput _ hb).2.1.trans_lt (Nat.pow_lt_pow_right (by decide) hw),
    (Nat.size_le.mp (hb p q).2).trans_le pow,(Nat.size_le.mp (hb p q).1).trans_le pow⟩

theorem readMatrix (input : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).credit) x (fun i => un (w i)))
    (idx : F (fun i => (j i).credit) x (fun i => un (k i).val))
    (hw : ∀ i, (j i).magnitude ≤ w i) :
    F (fun i => (j i).credit) x (fun i => mcode (w i) (numerator ((j i).A (k i)))) := by
  have den := readDenominator (k:=k) input cw idx
  unfold mcode
  refine (dimBits.weaken j input).gridBuild ?_
  intro κ g p q v e r c
  have bound := fun i => field_bounds (j (g i)) (hw (g i)) (k (g i)) (p i) (q i)
  obtain ⟨num,div⟩ := readEntry (j:=fun i => j (g i)) (k:=fun i => k (g i)) (p:=p) (q:=q)
    (input.weaken g e) (cw.weaken g e) (idx.weaken g e) r c
  let scale := fun i => denominator ((j (g i)).A (k (g i))) /
    ((j (g i)).A (k (g i)) (p i) (q i)).den
  have factor : F (fun i => (j (g i)).credit) v (fun i => fixed (w (g i)) (scale i)) := by
    refine ((den.weaken g e).binaryDiv div (fun _ => by simp)).congr fun i => ?_
    rw [fixed_length,fixed_exact (bound i).1,fixed_exact (bound i).2.1]
  have small (i : κ) : (scale i : ℤ).natAbs < 2^w (g i) := by
    rw [Int.natAbs_natCast]
    exact (Nat.div_le_self _ _).trans_lt (bound i).1
  exact factor.natCode.zmul num small (fun i => (bound i).2.2)

/-- All canonical rational input matrices, one integer packet per cleared
matrix, with every loop bound computed from the original framed input. -/
theorem input_matrices_width {w : Case → ℕ}
    (cw : F credit bits (fun i => un (w i))) (hw : ∀ i, i.magnitude ≤ w i) :
    F credit bits (fun i => vec (mcode (w i))
      (List.ofFn (fun j => numerator (i.A j)))) := by
  refine amount.gather (n:=a) (α:=fun i => Hom.Mat ℤ i.d) (e:=fun i => mcode (d:=i.d) (w i))
    (f:=fun i k => numerator (i.A k)) ?_
  intro κ j k u env idx
  exact readMatrix (j:=j) (k:=k) (w:=fun i => w (j i)) env
    (cw.weaken j env) idx (fun i => hw (j i))

theorem input_matrices :
    F credit bits (fun i => vec (mcode i.precision)
      (List.ofFn (fun j => numerator (i.A j)))) := by
  apply input_matrices_width prec
  intro i
  exact (Nat.le_succ i.magnitude).trans (Nat.le_mul_of_pos_left _ (by positivity))

#print axioms F.fixedProduct
#print axioms readDenominator
#print axioms field_bounds
#print axioms readMatrix
#print axioms input_matrices_width
#print axioms input_matrices
end Case
end FastLaw.TM
