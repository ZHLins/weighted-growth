import Bareiss
import Gram

namespace FastLaw.Bareiss
open Matrix WG.Height
variable {d k n s a m : ℕ}

section Verdict

variable (m : ℕ) (f : Fin k → Matrix (Fin d) (Fin d) ℤ)
  (x : Matrix (Fin d) (Fin d) ℤ)

/-- Independence of the old rows licenses every pivot before the final test. -/
theorem gram_good
    (h : LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
      ((t : Multiset (Fin d × Fin d)).map (fun p => (f i p.1 p.2 : ℚ))).prod)) :
    Good (fun u v => gramEntry u v m) k f := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    have v := h.comp Fin.castSucc (Fin.castSucc_injective k)
    rw [good_succ]
    exact ⟨ih _ v,(gramInt_det_iff m (Fin.init f)).mpr v⟩

theorem gram_verdict_snoc
    (h : LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
      ((t : Multiset (Fin d × Fin d)).map (fun p => (f i p.1 p.2 : ℚ))).prod)) :
    (run (fun u v => gramEntry u v m) k f).entry x x ≠ 0 ↔
      LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
        ((t : Multiset (Fin d × Fin d)).map (fun p => (extend f x i p.1 p.2 : ℚ))).prod) := by
  rw [invariant _ f (gram_good m f h)]
  exact gramInt_det_iff m (extend f x)

/-- Moving the new point from the last position to the first permutes rows
and columns simultaneously, without changing the tested determinant. -/
theorem gram_verdict
    (h : LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
      ((t : Multiset (Fin d × Fin d)).map (fun p => (f i p.1 p.2 : ℚ))).prod)) :
    (run (fun u v => gramEntry u v m) k f).entry x x ≠ 0 ↔
      LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
        ((t : Multiset (Fin d × Fin d)).map (fun p =>
          ((Fin.cons x f : Fin (k+1) → Matrix (Fin d) (Fin d) ℤ) i p.1 p.2 : ℚ))).prod) := by
  let g : Fin (k+1) → Matrix (Fin d) (Fin d) ℤ := Fin.cons x f
  let G := fun u v => gramEntry (d:=d) u v m
  rw [invariant _ f (gram_good m f h)]
  have eq : border G f x x = (block G g g).det := by
    rw [border,extend,Fin.snoc_eq_cons_rotate]
    exact det_submatrix_equiv_self (finRotate _) (block G g g)
  change border G f x x ≠ 0 ↔ _
  rw [eq]
  exact gramInt_det_iff m g
end Verdict

section Width
variable (A : Fin a → Matrix (Fin d) (Fin d) ℚ) (f : Fin k → List (Fin a))

private theorem extend_len {r : ℕ} (hf : ∀ i, (f i).length ≤ r)
    {x : List (Fin a)} (hx : x.length ≤ r) : ∀ i, (extend f x i).length ≤ r := by
  intro i
  induction i using Fin.lastCases <;> simp [extend,hx,hf]

private theorem extend_map (x : List (Fin a)) :
    extend (integerWord A ∘ f) (integerWord A x) = integerWord A ∘ extend f x := by
  funext i
  induction i using Fin.lastCases <;> simp [extend]

private theorem minor (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k+1 ≤ N d+1) (hm : m ≤ L d) (hf : ∀ i, (f i).length ≤ N d+1)
    {x y : List (Fin a)} (hx : x.length ≤ N d+1) (hy : y.length ≤ N d+1) :
    (border (fun u v => gramEntry u v m) (integerWord A ∘ f)
      (integerWord A x) (integerWord A y)).natAbs ≤ 2^(2^(31*d^3)*(s+1)) := by
  rw [border,extend_map,extend_map]
  exact gram_minor_height A hd hb hk hm _ _ (extend_len f hf hx) (extend_len f hf hy)

/-- A full fraction-free update on the polynomial kernel of cleared input
words, with the stored divisor, numerator before division, and new entry
all bounded. The independence hypothesis concerns only the old prefix.
The new pivot or the result of the update may vanish. -/
theorem gram_step (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k+2 ≤ N d+1) (hm : m ≤ L d) (hf : ∀ i, (f i).length ≤ N d+1)
    (ind : LinearIndependent ℚ (fun i (t : Sym (Fin d × Fin d) m) =>
      ((t : Multiset (Fin d × Fin d)).map
        (fun p => (integerWord A (f i) p.1 p.2 : ℚ))).prod))
    (p x y : List (Fin a)) (hp : p.length ≤ N d+1) (hx : x.length ≤ N d+1)
    (hy : y.length ≤ N d+1) :
    let G := fun u v => gramEntry (d:=d) u v m
    let w := integerWord A
    let r := run G k (w ∘ f)
    r.divisor ≠ 0 ∧ r.divisor ∣ r.top (w p) (w x) (w y) ∧
      ((r.next (w p)).entry (w x) (w y) =
        border G (extend (w ∘ f) (w p)) (w x) (w y)) ∧
      r.divisor.natAbs ≤ 2^(2^(31*d^3)*(s+1)) ∧
      (r.top (w p) (w x) (w y)).natAbs ≤ 2^(2^(33*d^3)*(s+1)) ∧
      ((r.next (w p)).entry (w x) (w y)).natAbs ≤ 2^(2^(31*d^3)*(s+1)) := by
  intro G w r
  have good := gram_good m (w ∘ f) ind
  have nz := (gramInt_det_iff m (w ∘ f)).mpr ind
  obtain ⟨h₁,h₂,h₃⟩ := exact_division G (w ∘ f) good nz (w p) (w x) (w y)
  refine ⟨h₁,h₂,h₃,?_,?_,?_⟩
  · rw [show r.divisor = _ from determinant G (w ∘ f) good]
    exact gram_minor_height A hd hb (by omega : k ≤ N d+1) hm f f hf hf
  · have b := invariant G (w ∘ f) good
    unfold r
    rw [b]
    have le : k+1 ≤ N d+1 := by omega
    exact bareiss_numerator_height d s hd (minor A f hd hb le hm hf hp hp)
      (minor A f hd hb le hm hf hx hy) (minor A f hd hb le hm hf hx hp)
      (minor A f hd hb le hm hf hp hy)
  · unfold r
    rw [h₃]
    unfold w
    rw [extend_map]
    exact minor A (extend f p) hd hb hk hm (extend_len f hf hp) hx hy

end Width

#print axioms gram_good
#print axioms gram_verdict_snoc
#print axioms gram_verdict
#print axioms gram_step
end FastLaw.Bareiss
