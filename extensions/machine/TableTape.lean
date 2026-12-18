import GridTape
import TableBounds
import Signed

namespace FastLaw.TM
open WG.Height WG.Tape WG.Gen Bareiss
variable {d k m s w a : ℕ}

def initialGram (m : ℕ) (f : Fin k → Hom.Mat ℚ d) (X : Hom.Mat ℚ d) :
    Fin (k+1) → Fin (k+1) → ℤ :=
  let v := extend (numerator ∘ f) (numerator X)
  fun i j => gramEntry (v i) (v j) m

def stateCode {n : ℕ} (w : ℕ) (t : State (Fin n)) : Bits :=
  duo (zcode w t.divisor) (gridCode w t.entry)

/-- Only stages 0 through k are read. The clamp allows an ordinary
natural-number loop index with no data-dependent type in the state. -/
def positions (k r : ℕ) : Fin r → Fin (k+1) :=
  fun i => ⟨min i.val k, Nat.lt_succ_of_le (min_le_right ..)⟩

def phase (m : ℕ) (f : Fin k → Hom.Mat ℚ d) (X : Hom.Mat ℚ d) (r : ℕ) :=
  (stages (fun u v => gramEntry u v m) (extend (numerator ∘ f) (numerator X))
    r (positions k r)).view

section Phase
variable {r : ℕ} (f : Fin k → Hom.Mat ℚ d) (X : Hom.Mat ℚ d)

theorem positions_eq (hr : r ≤ k) :
    positions k r = Fin.castSucc ∘ Fin.castLE hr := by
  funext i
  exact Fin.ext (min_eq_left (i.isLt.le.trans hr))

theorem phase_zero (m : ℕ) :
    phase m f X 0 = ⟨1,initialGram m f X⟩ := by
  simp [phase,stages,Table.view,grid,initialGram]

theorem phase_step (m : ℕ) (hr : r < k) :
    phase m f X (r+1) = (phase m f X r).next (⟨r,hr⟩ : Fin k).castSucc := by
  let G := fun u v => gramEntry (d:=d) u v m
  let V := extend (numerator ∘ f) (numerator X)
  have e : stages G V (r+1) (positions k (r+1)) =
      (stages G V r (positions k r)).advance (positions k (r+1) (Fin.last r)) := rfl
  have last : positions k (r+1) (Fin.last r) = (⟨r,hr⟩ : Fin k).castSucc :=
    Fin.ext (min_eq_left hr.le)
  change (stages G V (r+1) (positions k (r+1))).view = _
  rw [e,Table.advance_view,last]
  rfl

theorem phase_last (m : ℕ) :
    phase m f X k = (table (fun u v => gramEntry u v m) (numerator ∘ f) (numerator X)).view := by
  rw [phase,positions_eq le_rfl]
  rfl

theorem bit_margin (hd : 0 < d) (big : Hom.width d s ≤ w) :
    let M := 2^(2^(33*d^3)*(s+1))
    M < 2^w ∧ M*M < 2^w ∧ 2^(2^(35*d^3)*(s+1)) < 2^w := by
  have pos := pow_pos hd 3
  have bound (t : ℕ) (ht : t < 40*d^3) : 2^(2^t*(s+1)) < 2^w := by
    apply Nat.pow_lt_pow_right (by decide)
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide) ht) (Nat.succ_pos s)) big
  intro M
  refine ⟨bound _ (by omega),?_,bound _ (by omega)⟩
  unfold M
  rw [← pow_add,← two_mul,← mul_assoc,← pow_succ']
  exact bound _ (by omega)

structure StepSafe {n : ℕ} (w : ℕ) (t : State (Fin n)) (p : Fin n) : Prop where
  nz : t.divisor ≠ 0
  div : t.divisor.natAbs < 2^w
  entry : ∀ i j, (t.entry i j).natAbs < 2^w
  product : ∀ i j u v, (t.entry i j * t.entry u v).natAbs < 2^w
  top : ∀ i j, (t.top p i j).natAbs < 2^w
  exactDiv : ∀ i j, t.divisor ∣ t.top p i j

variable {A : Fin a → Hom.Mat ℚ d}

theorem phase_safe (safe : SafeTable A s m f X) (hd : 0 < d)
    (big : Hom.width d s ≤ w) (hr : r < k) :
    StepSafe w (phase m f X r) (⟨r,hr⟩ : Fin k).castSucc := by
  rw [phase,positions_eq hr.le]
  have inj : Function.Injective (Fin.castLE hr.le) :=
    fun _ _ e => Fin.ext (congrArg (fun j : Fin k => j.val) e)
  obtain ⟨_,nz,div,entries,step⟩ := safe.2 r _ inj
  obtain ⟨small,prod,top⟩ := bit_margin hd big
  refine ⟨nz,div.trans_lt small,fun i j => (entries i j).trans_lt small,?_,?_,?_⟩
  · intro i j u v
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul (entries i j) (entries u v)).trans_lt prod
  · exact fun i j => (step hr ⟨r,hr⟩ i j).2.1.trans_lt top
  · exact fun i j => (step hr ⟨r,hr⟩ i j).1

theorem phase_answer_small (safe : SafeTable A s m f X) (hd : 0 < d)
    (big : Hom.width d s ≤ w) :
    (table (fun u v => gramEntry u v m) (numerator ∘ f) (numerator X)).answer.natAbs < 2^w := by
  have h := (safe.2 k id Function.injective_id).2.2.2.1 (Fin.last k) (Fin.last k)
  exact h.trans_lt (bit_margin hd big).1
end Phase

section Machine
variable {ι : Type} {b k w : ι → ℕ} {x : ι → Bits}
  {t : (i : ι) → State (Fin (k i))} {p q r : (i : ι) → Fin (k i)}

theorem Fits.state (hw : Small b w) (hk : Small b k) (v : (i : ι) → State (Fin (k i))) :
    Fits b (fun i => stateCode (w i) (v i)) := by
  have div : Fits b (fun i => zcode (w i) (v i).divisor) :=
    (hw.add (Small.num b 1)).mono (fun _ => (zcode_length _ _).le)
  exact div.duo (Fits.grid hw hk _)

/-- Each entry reads the four old grid cells and the previous divisor.
Width is required for both products before the subtraction. -/
theorem F.nextCell (v : F b x (fun i => stateCode (w i) (t i)))
    (hp : F b x (fun i => un (p i).val))
    (hq : F b x (fun i => un (q i).val)) (hr : F b x (fun i => un (r i).val))
    (safe : ∀ i, StepSafe (w i) (t i) (p i)) :
    F b x (fun i => zcode (w i) (((t i).next (p i)).entry (q i) (r i))) := by
  have pp := v.snd.gridGet (p:=p) (q:=p) hp hp
  have qr := v.snd.gridGet (p:=q) (q:=r) hq hr
  have qp := v.snd.gridGet (p:=q) (q:=p) hq hp
  have pr := v.snd.gridGet (p:=p) (q:=r) hp hr
  have left := pp.zmul qr (fun i => (safe i).entry _ _) (fun i => (safe i).entry _ _)
  have right := qp.zmul pr (fun i => (safe i).entry _ _) (fun i => (safe i).entry _ _)
  have num := left.zsub right (fun i => (safe i).product _ _ _ _)
    (fun i => (safe i).product _ _ _ _)
  exact num.zdiv v.fst (fun i => (safe i).top _ _) (fun i => (safe i).div)
    (fun i => (safe i).exactDiv _ _) (fun i => (safe i).nz)

theorem F.tableStep (v : F b x (fun i => stateCode (w i) (t i)))
    (hp : F b x (fun i => un (p i).val)) (safe : ∀ i, StepSafe (w i) (t i) (p i)) :
    F b x (fun i => stateCode (w i) ((t i).next (p i))) := by
  have div := v.snd.gridGet (p:=p) (q:=p) hp hp
  refine div.pair (F.gridBuild (g:=fun i => ((t i).next (p i)).entry)
    v.snd.gridLength ?_)
  intro κ j a c u inp ha hc
  exact (v.weaken j inp).nextCell (p:=fun i => p (j i)) (q:=a) (r:=c)
    (hp.weaken j inp) ha hc (fun i => safe (j i))

variable {d s m a : ι → ℕ} {A : (i : ι) → Fin (a i) → Hom.Mat ℚ (d i)}
  {f : (i : ι) → Fin (k i) → Hom.Mat ℚ (d i)} {X : (i : ι) → Hom.Mat ℚ (d i)}

theorem F.tableState (hw : F b x (fun i => un (w i))) (hk : F b x (fun i => un (k i)))
    (initial : F b x (fun i => gridCode (w i) (initialGram (m i) (f i) (X i))))
    (safe : ∀ i, SafeTable (A i) (s i) (m i) (f i) (X i)) (hd : ∀ i, 0 < d i)
    (large : ∀ i, Hom.width (d i) (s i) ≤ w i) :
    F b x (fun i => stateCode (w i) (phase (m i) (f i) (X i) (k i))) := by
  let S := fun i j => stateCode (w i) (phase (m i) (f i) (X i) j)
  let proj := fun z : Ix k => z.val.1
  have size := Fits.state (hw.dst.number.sub proj)
    ((hk.dst.number.add (Small.num b 1)).sub proj)
    (fun z => phase (m (proj z)) (f (proj z)) (X (proj z)) z.val.2)
  refine hk.scan (s:=S) ?_ size ?_
  · apply ((hw.zconst 1).pair initial).congr
    intro i
    unfold S
    rw [phase_zero]
    rfl
  intro κ j l u lt _ idx old
  let pivot := fun i => (⟨l i,lt i⟩ : Fin (k (j i))).castSucc
  unfold S at old
  have adv := old.tableStep (p:=pivot) idx (fun i =>
    phase_safe (f (j i)) (X (j i)) (safe (j i)) (hd (j i)) (large (j i)) (lt i))
  apply adv.congr
  intro i
  unfold S
  rw [phase_step _ _ _ (lt i)]

theorem F.tableAnswer (hw : F b x (fun i => un (w i))) (hk : F b x (fun i => un (k i)))
    (initial : F b x (fun i => gridCode (w i) (initialGram (m i) (f i) (X i))))
    (safe : ∀ i, SafeTable (A i) (s i) (m i) (f i) (X i)) (hd : ∀ i, 0 < d i)
    (large : ∀ i, Hom.width (d i) (s i) ≤ w i) :
    F b x (fun i => zcode (w i) (table (fun u v => gramEntry u v (m i))
      (numerator ∘ f i) (numerator (X i))).answer) := by
  have v := hw.tableState hk initial safe hd large
  have out := v.snd.gridGet (p:=fun i => Fin.last (k i)) (q:=fun i => Fin.last (k i)) hk hk
  apply out.congr
  intro i
  rw [phase_last]
  rfl

theorem F.tableReject {B : (i : ι) → List (Hom.Mat ℚ (d i))}
    (hw : F b x (fun i => un (w i))) (hk : F b x (fun i => un (B i).length))
    (initial : F b x (fun i => gridCode (w i) (initialGram (m i) (B i).get (X i))))
    (safe : ∀ i, SafeTable (A i) (s i) (m i) (B i).get (X i)) (hd : ∀ i, 0 < d i)
    (large : ∀ i, Hom.width (d i) (s i) ≤ w i) :
    F b x (fun i => [Hom.reject (m i) (B i) (X i)]) := by
  have out := hw.tableAnswer hk initial safe hd large
  exact out.zeq (hw.zconst 0) (fun i =>
    phase_answer_small (B i).get (X i) (safe i) (hd i) (large i))
    (fun i => by simp)

end Machine

#check F.tableAnswer
#check F.tableReject
#print axioms positions_eq
#print axioms phase_zero
#print axioms phase_step
#print axioms phase_last
#print axioms bit_margin
#print axioms phase_safe
#print axioms phase_answer_small
#print axioms Fits.state
#print axioms F.nextCell
#print axioms F.tableStep
#print axioms F.tableState
#print axioms F.tableAnswer
#print axioms F.tableReject
end FastLaw.TM
