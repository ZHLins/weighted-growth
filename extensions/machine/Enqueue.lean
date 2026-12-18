import Queue
import MatrixOps
import InputFields
import Ask

namespace FastLaw.TM
open WG.Tape WG.Gen WG.Input WG.Height Hom
namespace Case

theorem mult_ok (i : Case) {X Y : Mat ℚ i.d}
    (hx : X ∈ short i.J (N i.d+1)) (hy : Y ∈ short i.J (N i.d+1)) :
    MulSafe i.precision (numerator X) (numerator Y) ∧
      numerator X * numerator Y = numerator (X*Y) := by
  obtain ⟨u,hu,rfl⟩ := Jshort i hx
  obtain ⟨v,hv,rfl⟩ := Jshort i hy
  rw [numerator_q,numerator_q,← qmul,numerator_q]
  exact ⟨eval_mul_safe (eval_safe i.A i.hd (canonical_bits i.A).2 u v hu hv) i.Jwide
    (Or.inl ⟨u,hu,rfl⟩) (Or.inl ⟨v,hv,rfl⟩),rfl⟩

def seeds (i : Case) := vec (rcode i.precision) (List.ofFn i.J)
theorem fuelProgram : F credit bits (fun i => un i.fuel) :=
  (cap.add (n:=fun _ => 1) (F.const fits_bits (un 1))).mul amount

variable {ι : Type} {j : ι → Case} {x : ι → Bits}
  {X : (i : ι) → Mat ℚ (j i).d} {V T : (i : ι) → List (Mat ℚ (j i).d)}

theorem offspring (input : F credit bits seeds)
    (orig : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (cand : F (fun i => (j i).credit) x (fun i => rcode (j i).precision (X i)))
    (hx : ∀ i, X i ∈ short (j i).J (N (j i).d+1)) :
    F (fun i => (j i).credit) x (fun i => vec (rcode (j i).precision) (children (j i).J (X i))) := by
  have cn := amount.weaken j orig
  apply F.ofFn (s:=fun i => rcode (j i).precision) (f:=fun i t => X i * (j i).J t) cn
  let idx := Σ i, Fin (j i).a
  let v : idx → ι := fun p => p.1
  let k : idx → Case := fun p => j p.1
  have size := cn.dst.number.sub v
  have n := (size.mono (s:=fun p : idx => p.2.val) (fun p => p.2.isLt.le)).unary
  have env := F.refl ((cn.src.sub v).duo n)
  have raw := orig.weaken v env.fst
  have right := (input.weaken k raw).getFn (f:=fun p => (k p).J)
    (s:=fun p => rcode (k p).precision) (j:=fun p => p.2) env.snd
  have left := cand.weaken v env.fst
  have h (p : idx) := mult_ok (k p) (hx p.1) (Y:=(k p).J p.2)
    ⟨[p.2],by simp,by simp,by simp⟩
  unfold rcode at left right
  exact (left.mmul right (prec.weaken k raw) (fun p => (h p).1)).congr
    (fun p => congrArg (mcode (k p).precision) (h p).2)

theorem process (input : F credit bits seeds)
    (orig : F (fun i => (j i).credit) x (fun i => (j i).bits))
    (state : F (fun i => (j i).credit) x
      (fun i => stageCode (j i).precision (V i,X i::T i)))
    (ok : ∀ i, Valid (j i).J (V i,X i)) :
    F (fun i => (j i).credit) x (fun i =>
      stageCode (j i).precision (advance (j i).J (V i,X i::T i))) := by
  have old := state.fst
  have q : F (fun i => (j i).credit) x (fun i =>
      digits (rcode (j i).precision (X i)) ++ vec (rcode (j i).precision) (T i)) :=
    state.snd.tail
  have cand := q.splitL
  have rest := q.splitR
  have ask := (prec.weaken j orig).ask ((decode.trans degree).weaken j orig)
    old cand (fun i => (j i).J) (fun i => (j i).hd) (fun i => (j i).Jbits)
    ok (fun _ => le_rfl)
  have next := offspring input orig cand (fun i => (ok i).2.2.2)
  have keep := (cand.vecCons (s:=fun i => rcode (j i).precision) old).pair
    (next.vecAppend rest)
  exact (ask.branch (old.pair rest) keep).congr fun i => by
    simp only [advance]
    split <;> rfl

#print axioms mult_ok
#print axioms offspring
#print axioms process
end Case
end FastLaw.TM
