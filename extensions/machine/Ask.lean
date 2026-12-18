import MatrixCode
import TableTape
import MatrixOps

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Height Bareiss

variable {ι : Type} {b w s d a : ι → ℕ} {x : ι → Bits}
  {B : (i : ι) → List (Hom.Mat ℚ (d i))} {X : (i : ι) → Hom.Mat ℚ (d i)}

theorem F.includeLast (lst : F b x (fun i => vec (rcode (w i)) (B i)))
    (cand : F b x (fun i => rcode (w i) (X i))) :
    F b x (fun i => vec (rcode (w i)) (List.ofFn (extend (B i).get (X i)))) := by
  apply (lst.append ((F.const lst.src [true]).append cand.wrap)).congr
  intro i
  rw [List.ofFn_succ']
  simp [extend,List.concat_eq_append,vec]

private theorem extend_numerator {d k : ℕ} (f : Fin k → Hom.Mat ℚ d) (Y : Hom.Mat ℚ d) :
    extend (numerator ∘ f) (numerator Y) = numerator ∘ extend f Y := by
  funext i
  induction i using Fin.lastCases <;> simp [extend]

/-- The ability to compute a single kernel entry on arbitrary short
inputs suffices for construction and elimination of the augmented grid.
There is no independence requirement on the new point. -/
theorem F.askVia (hw : F b x (fun i => un (w i)))
    (lst : F b x (fun i => vec (rcode (w i)) (B i)))
    (cand : F b x (fun i => rcode (w i) (X i)))
    (A : (i : ι) → Fin (a i) → Hom.Mat ℚ (d i))
    (hd : ∀ i, 0 < d i) (hb : ∀ i j, InputBits (A i j) (s i))
    (valid : ∀ i, Hom.Valid (A i) (B i,X i))
    (large : ∀ i, Hom.width (d i) (s i) ≤ w i)
    (cell : ∀ {κ : Type} (j : κ → ι) (Y Z : (i : κ) → Hom.Mat ℚ (d (j i)))
        {u : κ → Bits},
      (∀ i, Y i ∈ Hom.short (A (j i)) (N (d (j i))+1)) →
      (∀ i, Z i ∈ Hom.short (A (j i)) (N (d (j i))+1)) →
      F (fun i => b (j i)) u (fun i => x (j i)) →
      F (fun i => b (j i)) u (fun i => rcode (w (j i)) (Y i)) →
      F (fun i => b (j i)) u (fun i => rcode (w (j i)) (Z i)) →
      F (fun i => b (j i)) u (fun i => zcode (w (j i))
        (gramEntry (numerator (Y i)) (numerator (Z i)) (Hom.degree (d (j i)))))) :
    F b x (fun i => [Hom.reject (Hom.degree (d i)) (B i) (X i)]) := by
  have safe (i : ι) :
      SafeTable (A i) (s i) (Hom.degree (d i)) (B i).get (X i) := by
    obtain ⟨hk,ind,hf,hx⟩ := valid i
    exact safe_table (A i) (B i).get (X i) (hd i) (hb i) (hk.trans (Hom.cap_le _))
      (Hom.degree_bound _) hf hx ind
  refine hw.tableReject lst.vecLength ?_ safe hd large
  have whole := lst.includeLast cand
  refine F.gridBuild (lst.vecLength.add (F.const lst.src (un 1))) ?_
  intro κ j p q u inp ip iq
  let pts := fun i => extend (B (j i)).get (X (j i))
  have data := whole.weaken j inp
  have call := cell j (fun i => pts i (p i)) (fun i => pts i (q i))
    (fun i => (safe (j i)).1 _) (fun i => (safe (j i)).1 _) inp
    (data.getFn (j:=p) ip) (data.getFn (j:=q) iq)
  apply call.congr
  intro i
  simp only [initialGram,extend_numerator,Function.comp_apply,pts]

/-- A full membership query, including the initial kernel construction
from the coded list and candidate. The width and degree are computed
from the same input as both data arguments. -/
theorem F.ask (hw : F b x (fun i => un (w i)))
    (hm : F b x (fun i => un (Hom.degree (d i))))
    (lst : F b x (fun i => vec (rcode (w i)) (B i)))
    (cand : F b x (fun i => rcode (w i) (X i)))
    (A : (i : ι) → Fin (a i) → Hom.Mat ℚ (d i))
    (hd : ∀ i, 0 < d i) (hb : ∀ i j, InputBits (A i j) (s i))
    (valid : ∀ i, Hom.Valid (A i) (B i,X i))
    (large : ∀ i, Hom.width (d i) (s i) ≤ w i) :
    F b x (fun i => [Hom.reject (Hom.degree (d i)) (B i) (X i)]) := by
  refine hw.askVia lst cand A hd hb valid large ?_
  intro κ j Y Z u hy hz inp left right
  unfold rcode at left right
  exact left.gramPower right (hw.weaken j inp) (hm.weaken j inp) (fun i =>
    gram_safe (A (j i)) (hd (j i)) (hb (j i)) (Hom.degree_bound _) (Y i) (Z i)
      (hy i) (hz i) (large (j i)))

#check F.ask
#print axioms F.includeLast
#print axioms F.askVia
#print axioms F.ask
end FastLaw.TM
