import ModArith

namespace FastLaw.TM.Case

open WG.Tape WG.Gen WG.Input WG.Height

/-- Cost parameter for the residue algorithm. Only the original
framed input length is used, with no exponential dimension factor. -/
def pay (i : Case) := i.bits.length

theorem payFits : Fits pay bits := Small.self pay

theorem payDim : F pay bits (fun i => un i.d) := by
  have header : F pay bits (fun i => duo (WG.Bin.digits i.d) i.body) := F.refl payFits
  have size : Small pay (fun i => WG.Bin.val (WG.Bin.digits i.d)) := by
    refine (Small.self pay).mono fun i => ?_
    rw [WG.Bin.digits_val,pay]
    have := Residue.ten_square i
    have := Nat.le_self_pow (by decide : 2 ≠ 0) i.d
    omega
  exact (header.fst.fieldUnary size).congr fun i => by rw [WG.Bin.digits_val]

theorem payMag : F pay bits (fun i => un i.magnitude) := by
  have one := F.const payFits (un 1)
  exact (((F.refl payFits).length.mul ((payDim.mul payDim).add (n:=fun _ => 1) one)).add
    (n:=fun _ => 1) one)

theorem payPayload : F pay bits body :=
  (show F pay bits (fun i => duo (WG.Bin.digits i.d) i.body) from F.refl payFits).snd

theorem payAmount : F pay bits (fun i => un i.a) := by
  have a : F pay bits (fun i => encode i.d (canon i.A)) := payPayload
  exact (a.numRows payDim).congr fun i => by simp [canon]

variable {ι : Type} {w : ι → ℕ} {x : ι → Bits}

section Input
variable {j : ι → Case} {k : (i : ι) → Fin (j i).a}
  {p q : (i : ι) → Fin (j i).d}

theorem payFields (input : F (fun i => (j i).pay) x (fun i => (j i).bits))
    (idx : F (fun i => (j i).pay) x (fun i => un (k i).val)) (r : F (fun i => (j i).pay) x (fun i => un (p i).val))
    (c : F (fun i => (j i).pay) x (fun i => un (q i).val)) :
    let z := fun i => WG.Raw.put ((j i).A (k i) (p i) (q i))
    F (fun i => (j i).pay) x (fun i => (z i).p) ∧ F (fun i => (j i).pay) x (fun i => (z i).n) ∧ F (fun i => (j i).pay) x (fun i => (z i).d) := by
  let M := fun i (u : Fin (j i).a) (v t : Fin (j i).d) => WG.Raw.put ((j i).A u v t)
  exact F.matrixFields (M:=M) (p:=p) (q:=q) (j:=k)
    (payPayload.weaken j input) (payDim.weaken j input) idx r c

theorem payEntry (input : F (fun i => (j i).pay) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).pay) x (fun i => un (w i)))
    (idx : F (fun i => (j i).pay) x (fun i => un (k i).val))
    (r : F (fun i => (j i).pay) x (fun i => un (p i).val))
    (c : F (fun i => (j i).pay) x (fun i => un (q i).val)) :
    F (fun i => (j i).pay) x (fun i => zcode (w i) ((j i).A (k i) (p i) (q i)).num) ∧
    F (fun i => (j i).pay) x (fun i => fixed (w i) ((j i).A (k i) (p i) (q i)).den) := by
  obtain ⟨u,v,t⟩ := payFields (j:=j) (k:=k) (p:=p) (q:=q) input idx r c
  exact cw.readRational u v t

theorem payDenominator (input : F (fun i => (j i).pay) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).pay) x (fun i => un (w i)))
    (idx : F (fun i => (j i).pay) x (fun i => un (k i).val)) :
    F (fun i => (j i).pay) x (fun i => fixed (w i) (denominator ((j i).A (k i)))) := by
  have dim := payDim.weaken j input
  change F (fun i => (j i).pay) x (fun i =>
    fixed (w i) (∏ t : Fin (j i).d × Fin (j i).d, ((j i).A (k i) t.1 t.2).den))
  simp only [Fintype.prod_prod_type]
  refine dim.fixedProduct cw ?_
  intro κ g p v env r
  refine (dim.weaken g env).fixedProduct (cw.weaken g env) ?_
  intro ν h q u e c
  exact (payEntry (j:=fun i => j (g (h i))) (k:=fun i => k (g (h i)))
    (p:=fun i => p (h i)) (q:=q) ((input.weaken g env).weaken h e)
    ((cw.weaken g env).weaken h e) ((idx.weaken g env).weaken h e)
    (r.weaken h e) c).2

theorem payMatrix (input : F (fun i => (j i).pay) x (fun i => (j i).bits))
    (cw : F (fun i => (j i).pay) x (fun i => un (w i)))
    (idx : F (fun i => (j i).pay) x (fun i => un (k i).val))
    (hw : ∀ i, (j i).magnitude ≤ w i) :
    F (fun i => (j i).pay) x (fun i => mcode (w i) (numerator ((j i).A (k i)))) := by
  have den := payDenominator (k:=k) input cw idx
  unfold mcode
  refine (payDim.weaken j input).gridBuild ?_
  intro κ g p q v e r c
  have bound := fun i => field_bounds (j (g i)) (hw (g i)) (k (g i)) (p i) (q i)
  obtain ⟨num,div⟩ := payEntry (j:=fun i => j (g i)) (k:=fun i => k (g i)) (p:=p) (q:=q)
    (input.weaken g e) (cw.weaken g e) (idx.weaken g e) r c
  let scale := fun i => denominator ((j (g i)).A (k (g i))) /
    ((j (g i)).A (k (g i)) (p i) (q i)).den
  have factor : F (fun i => (j (g i)).pay) v (fun i => fixed (w (g i)) (scale i)) := by
    refine ((den.weaken g e).binaryDiv div (fun _ => by simp)).congr fun i => ?_
    rw [fixed_length,fixed_exact (bound i).1,fixed_exact (bound i).2.1]
  have small (i : κ) : (scale i : ℤ).natAbs < 2^w (g i) := by
    rw [Int.natAbs_natCast]
    exact (Nat.div_le_self _ _).trans_lt (bound i).1
  exact factor.natCode.zmul num small (fun i => (bound i).2.2)

end Input

theorem paySafe (i : Case) (k : Fin i.a) {w : ℕ} (hw : i.magnitude ≤ w) :
    EntrySafe w (numerator (i.A k)) := by
  have hb := clearInput _ ((canonical_bits i.A).2 k)
  intro p q
  exact (hb.2.2 p q).1.trans_lt (Nat.pow_lt_pow_right (by decide) hw)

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
theorem payLeaf {ι : Type} {j : ι → Case} {q w : ι → ℕ} [∀ i, NeZero (q i)]
    {X : (i : ι) → Hom.Mat (ZMod (q i)) (j i).d} {u : ι → Bits}
    (input : F (fun i => (j i).pay) u (fun i => (j i).bits))
    (a : F (fun i => (j i).pay) u (fun i => zmcode (w i) (X i)))
    (cw : F (fun i => (j i).pay) u (fun i => un (w i)))
    (cq : F (fun i => (j i).pay) u (fun i => fixed (w i) (q i)))
    (hq : ∀ i, 2 ≤ q i) (hw : ∀ i, (q i).size + (q i).size + (j i).d.size + 4 ≤ w i)
    (hm : ∀ i, (j i).magnitude + 2 ≤ w i) :
    F (fun i => (j i).pay) u (fun i => [Residue.reach (Residue.gen (j i) (q i)) 0 (X i)]) := by
  let A := fun i => Residue.gen (j i) (q i)
  have le (i : ι) : (j i).magnitude ≤ w i := by have := hm i; omega
  have scan : F (fun i => (j i).pay) u (fun i => [seen (A i) (X i) (j i).a]) := by
    refine (payAmount.weaken j input).scan (s:=fun i k => [seen (A i) (X i) k])
      ?_ (Small.num _ 1) ?_
    · exact (F.const input.src [false]).congr fun i => by simp [seen]
    intro κ f k v hk env idx old
    let z := fun i => (⟨k i,hk i⟩ : Fin (j (f i)).a)
    have width := cw.weaken f env
    have M := payMatrix (j:=fun i => j (f i)) (k:=z)
      (input.weaken f env) width idx (fun i => le (f i))
    have rem := M.zmreduce width (cq.weaken f env) (fun i => hq (f i))
      (fun i => hw (f i)) (fun i => paySafe _ _ (le (f i)))
    have test := rem.zmeq (a.weaken f env) (fun i => hq (f i)) (fun i => hw (f i))
    exact (old.branch (F.const old.src [true]) test).congr fun i =>
      seen_next (A (f i)) (X (f i)) (k i) (hk i)
  refine scan.congr fun i => ?_
  apply congrArg (fun t => [t])
  apply Bool.eq_iff_iff.mpr
  simp only [Residue.reach_zero,seen,decide_eq_true_eq,A,Fin.isLt,true_and]

#print axioms payLeaf
#print axioms payFits
#print axioms payDim
#print axioms payMag
#print axioms payAmount
#print axioms payEntry
#print axioms payDenominator
#print axioms payMatrix
#print axioms paySafe
end FastLaw.TM.Case
