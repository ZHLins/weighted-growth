import Integral
import Collection
import PairTest

namespace FastLaw.TM
open WG.Tape WG.Gen

variable {ι : Type} {b : ι → ℕ} {x : ι → Bits}
  {α : ι → Type} {s : (i : ι) → α i → Bits} {l : (i : ι) → List (α i)}

/-- A unary Boolean accumulator records the conjunction on the prefix.
The element program needs to be defined only on members of the list. -/
theorem F.all (cv : F b x (fun i => vec (s i) (l i))) (p : (i : ι) → α i → Bool)
    (test : ∀ {κ : Type} (j : κ → ι) (Y : (i : κ) → α (j i)) {u : κ → Bits},
      (∀ i, Y i ∈ l (j i)) →
      F (fun i => b (j i)) u (fun i => x (j i)) →
      F (fun i => b (j i)) u (fun i => s (j i) (Y i)) →
      F (fun i => b (j i)) u (fun i => [p (j i) (Y i)])) :
    F b x (fun i => [(l i).all (p i)]) := by
  let z := fun i k => ((l i).take k).all (p i)
  have state : F b x (fun i => [z i (l i).length]) := by
    refine cv.vecLength.scan (s:=fun i k => [z i k]) ?_ (Small.num _ 1) ?_
    · exact F.const cv.src [true]
    intro κ j k u lt inp idx old
    let pos := fun i => (⟨k i,lt i⟩ : Fin (l (j i)).length)
    let val := fun i => (l (j i)).get (pos i)
    have call := test j val (fun _ => List.get_mem ..) inp ((cv.weaken j inp).get (j:=pos) idx)
    apply (old.branch call (F.const old.src [false])).congr
    intro i
    unfold z
    rw [List.take_add_one,List.getElem?_eq_getElem (lt i),List.all_append]
    cases ((l (j i)).take (k i)).all (p (j i)) <;> simp [val,pos]
  exact state.congr fun i => by simp [z]

/-- Traverse every ordered pair, including equal positions. A single
pair program handles all positions in every list in the family. -/
theorem F.allPairs (cv : F b x (fun i => vec (s i) (l i)))
    (p : (i : ι) → α i → α i → Bool)
    (test : ∀ {κ : Type} (j : κ → ι) (Y Z : (i : κ) → α (j i)) {u : κ → Bits},
      (∀ i, Y i ∈ l (j i)) → (∀ i, Z i ∈ l (j i)) →
      F (fun i => b (j i)) u (fun i => x (j i)) →
      F (fun i => b (j i)) u (fun i => s (j i) (Y i)) →
      F (fun i => b (j i)) u (fun i => s (j i) (Z i)) →
      F (fun i => b (j i)) u (fun i => [p (j i) (Y i) (Z i)])) :
    F b x (fun i => [(l i).all (fun y => (l i).all (p i y))]) := by
  refine cv.all (fun i y => (l i).all (p i y)) ?_
  intro κ j Y u hy inp left
  refine (cv.weaken j inp).all (fun i => p (j i) (Y i)) ?_
  intro τ q Z v hz orig right
  exact test (j ∘ q) (fun i => Y (q i)) Z (fun i => hy (q i)) hz
    (inp.weaken q orig) (left.weaken q orig) right

namespace Case

def pairBit (i : Case) (X Y : Hom.Mat ℚ i.d) : Bool :=
  let v := pairLaw (· * ·) i.d (B i.d - 1) X Y
  WG.Power.entriesEqual v.1 v.2

theorem finishVia (h : F credit bits (fun i => vec (rcode i.precision) (Hom.basis i.J)))
    (test : ∀ {κ : Type} (j : κ → Case) (Y Z : (i : κ) → Hom.Mat ℚ (j i).d)
        {u : κ → Bits},
      F (fun i => credit (j i)) u (fun i => bits (j i)) →
      F (fun i => credit (j i)) u (fun i => rcode (j i).precision (Y i)) →
      F (fun i => credit (j i)) u (fun i => rcode (j i).precision (Z i)) →
      (∀ i, Y i ∈ Hom.short (j i).J (N (j i).d+1)) →
      (∀ i, Z i ∈ Hom.short (j i).J (N (j i).d+1)) →
      F (fun i => credit (j i)) u (fun i => [pairBit (j i) (Y i) (Z i)])) :
    F credit bits out := by
  have short (i : Case) (Y : Hom.Mat ℚ i.d) (hy : Y ∈ Hom.basis i.J) :
      Y ∈ Hom.short i.J (N i.d+1) :=
    Hom.longer i.J ((Hom.representatives i.J).2.2 Y hy) (Nat.le_succ _)
  have result : F credit bits (fun i => [Hom.answer i.J]) := by
    refine h.allPairs pairBit ?_
    intro κ j Y Z u hy hz inp left right
    exact test j Y Z inp left right (fun t => short _ _ (hy t)) (fun t => short _ _ (hz t))
  exact result.congr fun i => congrArg (fun u => [u]) (Janswer i)

theorem finish (h : F credit bits (fun i => vec (rcode i.precision) (Hom.basis i.J))) :
    F credit bits out := by
  refine finishVia h ?_
  intro κ j Y Z u inp left right hy hz
  exact F.testPair (j:=j) (X:=Y) (Y:=Z) inp left right hy hz

#print axioms F.all
#print axioms F.allPairs
#print axioms finishVia
#check finish
#print axioms finish
end Case
end FastLaw.TM
