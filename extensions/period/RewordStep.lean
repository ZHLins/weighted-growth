import BareissGram
import GramBits
import HomBasis

namespace FastLaw.Bareiss

open WG.Height
variable {d k a m s : ℕ}

section
variable (A : Fin a → Hom.Mat ℚ d)

/-- Choose a short representative for each matrix separately. No consistency
of the representatives is required, since denominators are recomputed from
the rational products. -/
theorem reword_minor (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k ≤ N d + 1) (hm : m ≤ L d) (f g : Fin k → Hom.Mat ℚ d)
    (hf : ∀ i, f i ∈ Hom.short A (N d+1)) (hg : ∀ i, g i ∈ Hom.short A (N d+1)) :
    (block (fun u v => gramEntry u v m) (numerator ∘ f) (numerator ∘ g)).det.natAbs
      ≤ 2^(2^(33*d^3)*(s+1)) := by
  have rep (v : Fin k → Hom.Mat ℚ d) (h : ∀ i, v i ∈ Hom.short A (N d+1)) :
      ∃ w : Fin k → List (Fin a), (∀ i, (w i).length ≤ N d+1) ∧ numerator ∘ v = reword A ∘ w := by
    change ∀ i, ∃ w : List (Fin a), w ≠ [] ∧ w.length ≤ N d+1 ∧ (w.map A).prod = v i at h
    choose w hw using h
    refine ⟨w, fun i => (hw i).2.1, ?_⟩
    funext i
    simp only [Function.comp_apply, reword, (hw i).2.2]
  obtain ⟨u,hu,eu⟩ := rep f hf
  obtain ⟨v,hv,ev⟩ := rep g hg
  rw [eu,ev]
  exact reword_gram_minor_height A hd hb hk hm u v hu hv

private theorem extend_short {f : Fin k → Hom.Mat ℚ d} {x : Hom.Mat ℚ d}
    (hf : ∀ i, f i ∈ Hom.short A (N d+1)) (hx : x ∈ Hom.short A (N d+1)) :
    ∀ i, extend f x i ∈ Hom.short A (N d+1) := by
  intro i
  induction i using Fin.lastCases <;> simp [extend,hx,hf]

private theorem extend_num (f : Fin k → Hom.Mat ℚ d) (x : Hom.Mat ℚ d) :
    extend (numerator ∘ f) (numerator x) = numerator ∘ extend f x := by
  funext i
  induction i using Fin.lastCases <;> simp [extend]

variable (f : Fin k → Hom.Mat ℚ d)

theorem reword_border (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k+1 ≤ N d+1) (hm : m ≤ L d) (hf : ∀ i, f i ∈ Hom.short A (N d+1))
    {x y : Hom.Mat ℚ d} (hx : x ∈ Hom.short A (N d+1)) (hy : y ∈ Hom.short A (N d+1)) :
    (border (fun u v => gramEntry u v m) (numerator ∘ f)
      (numerator x) (numerator y)).natAbs ≤ 2^(2^(33*d^3)*(s+1)) := by
  rw [border,extend_num,extend_num]
  exact reword_minor A hd hb hk hm _ _ (extend_short A hf hx) (extend_short A hf hy)

/-- The bounds hold simultaneously for every pair of short arguments, including
repeated rows or columns, already eliminated rows, and the final candidate. -/
theorem reword_table (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k+1 ≤ N d+1) (hm : m ≤ L d) (hf : ∀ i, f i ∈ Hom.short A (N d+1))
    (ind : LinearIndependent ℚ (fun i => Hom.lift m (f i))) :
    let G := fun u v => gramEntry (d:=d) u v m
    let r := run G k (numerator ∘ f)
    r.divisor ≠ 0 ∧ r.divisor.natAbs ≤ 2^(2^(33*d^3)*(s+1)) ∧
      ∀ x y : Hom.Mat ℚ d, x ∈ Hom.short A (N d+1) → y ∈ Hom.short A (N d+1) →
        (r.entry (numerator x) (numerator y)).natAbs ≤ 2^(2^(33*d^3)*(s+1)) := by
  intro G r
  have h := (Hom.clear_independent m f).mpr ind
  have good := gram_good m (numerator ∘ f) h
  unfold r
  rw [invariant G (numerator ∘ f) good]
  exact ⟨(gramInt_det_iff m (numerator ∘ f)).mpr h,
    reword_minor A hd hb (by omega : k ≤ N d+1) hm f f hf hf,
    fun _ _ hx hy => reword_border A f hd hb hk hm hf hx hy⟩

/-- The four operands, numerator, divisor and output belong to the actual
fraction-free recurrence. Only the old pivot prefix must be independent. -/
theorem reword_step (hd : 0 < d) (hb : ∀ i, InputBits (A i) s)
    (hk : k+2 ≤ N d+1) (hm : m ≤ L d) (hf : ∀ i, f i ∈ Hom.short A (N d+1))
    (ind : LinearIndependent ℚ (fun i => Hom.lift m (f i)))
    (p x y : Hom.Mat ℚ d) (hp : p ∈ Hom.short A (N d+1))
    (hx : x ∈ Hom.short A (N d+1)) (hy : y ∈ Hom.short A (N d+1)) :
    let G := fun u v => gramEntry (d:=d) u v m
    let r := run G k (numerator ∘ f)
    let P := numerator p
    let X := numerator x
    let Y := numerator y
    let B := 2^(2^(33*d^3)*(s+1))
    r.divisor ≠ 0 ∧ r.divisor ∣ r.top P X Y ∧
      ((r.next P).entry X Y = border G (extend (numerator ∘ f) P) X Y) ∧
      r.divisor.natAbs ≤ B ∧
      (r.entry P P).natAbs ≤ B ∧ (r.entry X Y).natAbs ≤ B ∧
      (r.entry X P).natAbs ≤ B ∧ (r.entry P Y).natAbs ≤ B ∧
      (r.top P X Y).natAbs ≤ 2^(2^(35*d^3)*(s+1)) ∧
      ((r.next P).entry X Y).natAbs ≤ B := by
  intro G r P X Y B
  have h := (Hom.clear_independent m f).mpr ind
  have good := gram_good m (numerator ∘ f) h
  have nz := (gramInt_det_iff m (numerator ∘ f)).mpr h
  obtain ⟨hn,dvd,eq⟩ := exact_division G (numerator ∘ f) good nz P X Y
  obtain ⟨_,divb,t⟩ := reword_table A f hd hb (by omega) hm hf ind
  have pp := t p p hp hp
  have xy := t x y hx hy
  have xp := t x p hx hp
  have py := t p y hp hy
  refine ⟨hn,dvd,eq,divb,pp,xy,xp,py,
    reword_bareiss_numerator_height d s hd pp xy xp py,?_⟩
  unfold r
  rw [eq]
  unfold P
  rw [extend_num]
  exact reword_border A (extend f p) hd hb hk hm (extend_short A hf hp) hx hy

end

#print axioms reword_minor
#print axioms reword_border
#print axioms reword_table
#print axioms reword_step

end FastLaw.Bareiss
