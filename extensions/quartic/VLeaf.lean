import VMod
import VRead
import VExponent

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
theorem V.fixedProduct {f : (i : ι) → Fin (n i) → ℕ}
    (count : V b x (fun i => un (n i))) (cw : V b x (fun i => un (w i)))
    (cell : ∀ {κ : Type} (j : κ → ι) (k : (a : κ) → Fin (n (j a))) {u : κ → Bits},
      V (fun a => b (j a)) u (fun a => x (j a)) →
      V (fun a => b (j a)) u (fun a => un (k a).val) →
      V (fun a => b (j a)) u (fun a => fixed (w (j a)) (f (j a) (k a)))) :
    V b x (fun i => fixed (w i) (∏ j, f i j)) := by
  let code := fun i r => fixed (w i) (∏ j ∈ earlier r, f i j)
  have start : V b x (fun i => code i 0) := by
    refine (cw.zconst 1).zabs.congr fun i => ?_
    simp [code,earlier]
  have bounded : Sized (subB b n) (fun j => code j.val.1 j.val.2) :=
    Lin.mono (cw.dst.number.sub (fun j : Ix n => j.val.1))
      (fun _ => (fixed_length _ _).le)
  have finish : V b x (fun i => code i (n i)) := by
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

#print axioms V.fixedProduct
end FastLaw.TM

namespace FastLaw.TM.Case

open WG.Tape WG.Gen WG.Input WG.Height

theorem localDim : V budget bits (fun i => un i.d) := by
  have header : V budget bits (fun i => duo (WG.Bin.digits i.d) i.body) := V.refl rawFits
  have size : Lin budget (fun i => WG.Bin.val (WG.Bin.digits i.d)) := by
    refine (Lin.mono rawFits (s:=pay) (fun _ => le_rfl)).mono fun i => ?_
    rw [WG.Bin.digits_val,pay]
    have := Residue.ten_square i
    have := Nat.le_self_pow (by decide : 2 ≠ 0) i.d
    omega
  exact (header.fst.fieldUnary size).congr fun i => by rw [WG.Bin.digits_val]

theorem localMag : V budget bits (fun i => un i.magnitude) := by
  have one := V.const rawFits (un 1)
  exact (((V.refl rawFits).length.mul ((localDim.mul localDim grid_big.sq).add (n:=fun _ => 1) one) magFits).add
    (n:=fun _ => 1) one)

theorem localPayload : V budget bits body :=
  (show V budget bits (fun i => duo (WG.Bin.digits i.d) i.body) from V.refl rawFits).snd

theorem localAmount : V budget bits (fun i => un i.a) := by
  have a : V budget bits (fun i => encode i.d (canon i.A)) := localPayload
  exact (a.numRows localDim grid_big.sq).congr fun i => by simp [canon]

variable {ι : Type} {w : ι → ℕ} {x : ι → Bits}

section Input
variable {j : ι → Case} {k : (i : ι) → Fin (j i).a}
  {p q : (i : ι) → Fin (j i).d}

theorem localFields (input : V (fun i => (j i).budget) x (fun i => (j i).bits))
    (idx : V (fun i => (j i).budget) x (fun i => un (k i).val)) (r : V (fun i => (j i).budget) x (fun i => un (p i).val))
    (c : V (fun i => (j i).budget) x (fun i => un (q i).val)) :
    let z := fun i => WG.Raw.put ((j i).A (k i) (p i) (q i))
    V (fun i => (j i).budget) x (fun i => (z i).p) ∧ V (fun i => (j i).budget) x (fun i => (z i).n) ∧ V (fun i => (j i).budget) x (fun i => (z i).d) := by
  let M := fun i (u : Fin (j i).a) (v t : Fin (j i).d) => WG.Raw.put ((j i).A u v t)
  exact V.matrixFields (M:=M) (p:=p) (q:=q) (j:=k)
    (localPayload.weaken j input) (localDim.weaken j input) idx r c (grid_big.sq.sub j)

theorem localEntry (input : V (fun i => (j i).budget) x (fun i => (j i).bits))
    (cw : V (fun i => (j i).budget) x (fun i => un (w i)))
    (idx : V (fun i => (j i).budget) x (fun i => un (k i).val))
    (r : V (fun i => (j i).budget) x (fun i => un (p i).val))
    (c : V (fun i => (j i).budget) x (fun i => un (q i).val)) :
    V (fun i => (j i).budget) x (fun i => zcode (w i) ((j i).A (k i) (p i) (q i)).num) ∧
    V (fun i => (j i).budget) x (fun i => fixed (w i) ((j i).A (k i) (p i) (q i)).den) := by
  obtain ⟨u,v,t⟩ := localFields (j:=j) (k:=k) (p:=p) (q:=q) input idx r c
  exact cw.readRational u v t

theorem localDenominator (input : V (fun i => (j i).budget) x (fun i => (j i).bits))
    (cw : V (fun i => (j i).budget) x (fun i => un (w i)))
    (idx : V (fun i => (j i).budget) x (fun i => un (k i).val)) :
    V (fun i => (j i).budget) x (fun i => fixed (w i) (denominator ((j i).A (k i)))) := by
  have dim := localDim.weaken j input
  change V (fun i => (j i).budget) x (fun i =>
    fixed (w i) (∏ t : Fin (j i).d × Fin (j i).d, ((j i).A (k i) t.1 t.2).den))
  simp only [Fintype.prod_prod_type]
  refine dim.fixedProduct cw ?_
  intro κ g p v env r
  refine (dim.weaken g env).fixedProduct (cw.weaken g env) ?_
  intro ν h q u e c
  exact (localEntry (j:=fun i => j (g (h i))) (k:=fun i => k (g (h i)))
    (p:=fun i => p (h i)) (q:=q) ((input.weaken g env).weaken h e)
    ((cw.weaken g env).weaken h e) ((idx.weaken g env).weaken h e)
    (r.weaken h e) c).2

theorem localMatrix (input : V (fun i => (j i).budget) x (fun i => (j i).bits))
    (cw : V (fun i => (j i).budget) x (fun i => un (w i)))
    (idx : V (fun i => (j i).budget) x (fun i => un (k i).val))
    (hw : ∀ i, (j i).magnitude ≤ w i)
    (room : GridRoom (fun i => (j i).budget) (fun i => (j i).d) w) :
    V (fun i => (j i).budget) x (fun i => mcode (w i) (numerator ((j i).A (k i)))) := by
  have den := localDenominator (k:=k) input cw idx
  unfold mcode
  refine (localDim.weaken j input).gridBuild room ?_
  intro κ g p q v e r c
  have bound := fun i => field_bounds (j (g i)) (hw (g i)) (k (g i)) (p i) (q i)
  obtain ⟨num,div⟩ := localEntry (j:=fun i => j (g i)) (k:=fun i => k (g i)) (p:=p) (q:=q)
    (input.weaken g e) (cw.weaken g e) (idx.weaken g e) r c
  let scale := fun i => denominator ((j (g i)).A (k (g i))) /
    ((j (g i)).A (k (g i)) (p i) (q i)).den
  have factor : V (fun i => (j (g i)).budget) v (fun i => fixed (w (g i)) (scale i)) := by
    refine ((den.weaken g e).binaryDiv div (fun _ => by simp)).congr fun i => ?_
    rw [fixed_length,fixed_exact (bound i).1,fixed_exact (bound i).2.1]
  have small (i : κ) : (scale i : ℤ).natAbs < 2^w (g i) := by
    rw [Int.natAbs_natCast]
    exact (Nat.div_le_self _ _).trans_lt (bound i).1
  exact factor.natCode.zmul num small (fun i => (bound i).2.2)

end Input

private def seen {M : Type} [DecidableEq M] {a : ℕ}
    (A : Fin a → M) (X : M) (k : ℕ) : Bool :=
  decide (∃ r, r.val < k ∧ A r = X)

private theorem seen_next {M : Type} [DecidableEq M] {a : ℕ}
    (A : Fin a → M) (X : M) (k : ℕ) (hk : k < a) :
    (if seen A X k then [true] else [decide (A ⟨k,hk⟩ = X)]) = [seen A X (k+1)] := by
  have e : seen A X (k+1) = (seen A X k || decide (A ⟨k,hk⟩ = X)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [seen, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨r,l,eq⟩
      by_cases h : r.val < k
      · exact Or.inl ⟨r,h,eq⟩
      have id : (⟨k,hk⟩ : Fin a) = r := Fin.ext (by dsimp; omega)
      exact Or.inr (id ▸ eq : A ⟨k,hk⟩ = X)
    · rintro (⟨r,l,eq⟩|eq)
      · exact ⟨r,Nat.lt_succ_of_lt l,eq⟩
      exact ⟨⟨k,hk⟩, Nat.lt_succ_self k, eq⟩
  rw [e]
  cases seen A X k <;> rfl

/-- One depth-zero query. Scan the nonempty list of generators, clearing
a single matrix at a time and reducing it before the equality test. -/
theorem localLeaf {ι : Type} {j : ι → Case} {q w : ι → ℕ} [∀ i, NeZero (q i)]
    {X : (i : ι) → Hom.Mat (ZMod (q i)) (j i).d} {u : ι → Bits}
    (input : V (fun i => (j i).budget) u (fun i => (j i).bits))
    (a : V (fun i => (j i).budget) u (fun i => zmcode (w i) (X i)))
    (cw : V (fun i => (j i).budget) u (fun i => un (w i)))
    (cq : V (fun i => (j i).budget) u (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (j i).d.size + 4 ≤ w i)
    (hm : ∀ i, (j i).magnitude + 2 ≤ w i)
    (room : GridRoom (fun i => (j i).budget) (fun i => (j i).d) w) :
    V (fun i => (j i).budget) u (fun i => [Residue.reach (Residue.gen (j i) (q i)) 0 (X i)]) := by
  let A := fun i => Residue.gen (j i) (q i)
  have le (i : ι) : (j i).magnitude ≤ w i := by have := hm i; omega
  have scan : V (fun i => (j i).budget) u (fun i => [seen (A i) (X i) (j i).a]) := by
    refine (localAmount.weaken j input).scan (s:=fun i k => [seen (A i) (X i) k])
      ?_ (Lin.num _ 1) ?_
    · exact (V.const input.src [false]).congr fun i => by simp [seen]
    intro κ f k v hk env idx old
    let z := fun i => (⟨k i,hk i⟩ : Fin (j (f i)).a)
    have width := cw.weaken f env
    have M := localMatrix (j:=fun i => j (f i)) (k:=z)
      (input.weaken f env) width idx (fun i => le (f i)) (room.sub f)
    have rem := M.zmreduce width (cq.weaken f env) (fun i => hq (f i))
      (fun i => hw (f i)) (fun i => paySafe _ _ (le (f i)))
    have test := rem.zmeq (a.weaken f env) (fun i => hq (f i)) (fun i => hw (f i))
    exact (old.branch (V.const old.src [true]) test).congr fun i =>
      seen_next (A (f i)) (X (f i)) (k i) (hk i)
  refine scan.congr fun i => ?_
  apply congrArg (fun t => [t])
  apply Bool.eq_iff_iff.mpr
  simp only [Residue.reach_zero,seen,decide_eq_true_eq,A,Fin.isLt,true_and]

#print axioms localDim
#print axioms localMatrix
#print axioms localLeaf
end FastLaw.TM.Case
