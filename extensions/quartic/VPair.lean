import Lin

namespace FastLaw.TM
open WG.Tape WG.Input
variable {ι : Type} {b : ι → ℕ} {x y z : ι → Bits}

theorem Caps.insert {L : ℕ} {s : Store} (h : Caps L s) {a : Bits} (e : a.length ≤ L) :
    Caps L (insertTape a s) := by
  intro i
  match i with
  | 0 => exact h 0
  | 1 => exact e
  | j+2 => exact h (j+1)

theorem BRun.shift {L : ℕ} {p : Op} {s t : Store} (h : BRun L p s t)
    {a : Bits} (e : a.length ≤ L) : BRun L (lift p) (insertTape a s) (insertTape a t) := by
  induction h with
  | skip h => exact .skip (h.insert e)
  | @push s i b h g =>
    rw [put_gap,lift,← at_gap a s i]
    apply BRun.push (h.insert e)
    rw [at_gap,← put_gap]
    exact g.insert e
  | @pop s i h =>
    rw [put_gap,lift]
    simpa only [at_gap] using BRun.pop (i:=gap i) (h.insert e)
  | seq _ _ ha hb => exact .seq ha hb
  | yes he _ ih => exact .yes (by rw [top,at_gap]; exact he) ih
  | no he _ ih => exact .no (by rw [top,at_gap]; exact he) ih
  | stop he h => exact .stop (by rw [top,at_gap]; exact he) (h.insert e)
  | more he _ _ h1 h2 => exact .more (by rw [top,at_gap]; exact he) h1 h2

theorem BRun.cut {L : ℕ} {a : Bool} {s : Bits} (h : Caps L (init (a::s))) :
    BRun L (.pop 0) (init (a::s)) (init s) := by
  simpa only [init,put,Function.update_self,List.tail_cons,Function.update_idem]
    using BRun.pop (i:=0) h

theorem BRun.dipWord {L : ℕ} {p : Op} {u v : Bits} (h : BRun L p (init u) (init v))
    (a : Bits) : BRun (L+11*a.length+6) (dip p)
    (init (digits a ++ u)) (init (digits a ++ v)) := by
  have f := flip_runs (i := 0) (j := 1) (by decide) a u
    (WG.Tape.pair (digits a ++ u) []) rfl
  rw [pair1,List.append_nil,pair_set0,pair_set1,pair_init] at f
  have g := flip_runs (i := 1) (j := 0) (by decide) a.reverse []
    (WG.Tape.pair v (digits a.reverse)) (by rw [pair1,List.append_nil])
  rw [pair0,List.reverse_reverse,pair_set1,pair_set0,pair_init,List.length_reverse] at g
  have e : (digits a.reverse).length ≤ L+(2*a.length+1) := by
    rw [digits_len,List.length_reverse]; omega
  have sz : u.length ≤ L := h.src 0
  have mid : BRun (L+(2*a.length+1)) (lift p)
      (WG.Tape.pair u (digits a.reverse)) (WG.Tape.pair v (digits a.reverse)) :=
    (h.mono (by omega)).shift e
  refine .seq (.of_runs f ?_) (.seq (mid.mono (by omega)) (.of_runs g ?_))
  · intro j
    have z := Caps.init (x:=digits a ++ u) (L:=L+(2*a.length+1))
      (by rw [List.length_append,digits_len];omega) j
    omega
  · intro j
    have := mid.dst j
    omega

theorem Space.dipWord (h : Space b x y) (v : Sized b z) :
    Space b (fun i => digits (z i) ++ x i) (fun i => digits (z i) ++ y i) := by
  obtain ⟨k,p,r⟩ := h
  obtain ⟨l,e⟩ := (Lin.scale v 11).add (Lin.num b 6)
  refine ⟨k+l,dip p,fun i s => ?_⟩
  rw [List.append_assoc,List.append_assoc,Nat.add_mul]
  specialize e i
  dsimp only at e
  exact ((r i s).dipWord (z i)).mono (by omega)

theorem V.both (h : V b x y) (k : V b x z) :
    Space b (fun i => digits (x i)) (fun i => digits (y i) ++ digits (z i)) := by
  have copy : Space b (fun i => digits (x i)) (fun i => digits (x i) ++ digits (x i)) :=
    Space.pass clone h.src.pack (h.src.linear 100) (fun i => clone_ok (x i))
  exact copy.trans ((h.2.keep h.src.pack).trans (k.2.dipWord h.dst))

theorem V.append (h : V b x y) (k : V b x z) : V b x (fun i => y i ++ z i) := by
  refine ⟨h.src,(h.both k).trans (Space.pass WG.Gen.joinP
    (h.dst.duo k.dst) (h.dst.linear 18) (fun i => ?_))⟩
  exact (WG.Gen.join_ok _ _).le (by omega)

theorem V.wrap (h : V b x y) : V b x (fun i => digits (y i)) := by
  refine ⟨h.src,h.2.trans (Space.pass WG.Gen.sealP h.dst.pack (h.dst.linear 40)
    (fun i => ?_))⟩
  exact (WG.Gen.seal_ok _).le (by rw [digits_len]; omega)

theorem V.pair (h : V b x y) (k : V b x z) :
    V b x (fun i => digits (y i) ++ digits (z i)) :=
  h.wrap.append k.wrap

theorem V.peel (h : V b x (fun i => digits (y i) ++ z i)) :
    Sized b y ∧ Sized b z ∧
    Space b (fun i => digits (x i)) (fun i => digits (y i) ++ digits (z i)) := by
  have left : Sized b y := Lin.mono h.dst (fun i => by rw [List.length_append,digits_len];omega)
  have right : Sized b z := Lin.mono h.dst (fun i => by rw [List.length_append];omega)
  refine ⟨left,right,h.2.trans (Space.pass WG.Gen.peel h.dst.pack (left.linear 24)
    (fun i => ?_))⟩
  exact (WG.Gen.peel_ok _ _).le (by omega)

theorem V.splitL (h : V b x (fun i => digits (y i) ++ z i)) : V b x y := by
  obtain ⟨left,right,r⟩ := h.peel
  have e := r.trans ((Space.drop right).dipWord left)
  exact ⟨h.src,by simpa only [List.append_nil] using e⟩

theorem V.splitR (h : V b x (fun i => digits (y i) ++ z i)) : V b x z := by
  obtain ⟨left,right,r⟩ := h.peel
  exact ⟨h.src,r.trans ((Space.drop left).keep right.pack)⟩

theorem V.fst (h : V b x (fun i => digits (y i) ++ digits (z i))) : V b x y :=
  h.splitL

theorem V.snd (h : V b x (fun i => digits (y i) ++ digits (z i))) : V b x z := by
  have r : V b x (fun i => digits (z i) ++ []) :=
    h.splitR.congr (fun i => (List.append_nil _).symm)
  exact r.splitL

#print axioms BRun.shift
#print axioms BRun.cut
#print axioms BRun.dipWord
#print axioms Space.dipWord
#print axioms V.both
#print axioms V.append
#print axioms V.pair
#print axioms V.fst
#print axioms V.snd
open WG.Gen

theorem V.isEmpty (h : V b x y) : V b x (fun i => [(y i).isEmpty]) := by
  refine ⟨h.src,h.2.trans (Space.pass (.cond 0 (answer false) (answer true)) h.dst.pack (h.dst.linear 16) (fun i => ?_))⟩
  dsimp only
  cases y i with
  | nil => exact (no (answer_ok true [])).le (by decide)
  | cons v s => exact (yes (answer_ok false (v::s))).le (by simp [digits_len];omega)

theorem V.head (h : V b x y) : V b x (fun i => [(y i).headD false]) := by
  refine ⟨h.src,h.2.trans (Space.pass (.cond 0 (.seq (.pop 0)
    (.cond 0 (.seq (.pop 0) (answer true)) (.seq (.pop 0) (answer false))))
    (answer false)) h.dst.pack (h.dst.linear 20) (fun i => ?_))⟩
  dsimp only
  cases y i with
  | nil => exact (no (answer_ok false [])).le (by decide)
  | cons v s =>
    cases v
    · exact (yes ((cut true _).thenDo (no ((cut false _).thenDo (answer_ok false s))))).le
        (by simp [digits_len];omega)
    · exact (yes ((cut true _).thenDo (yes ((cut true _).thenDo (answer_ok true s))))).le
        (by simp [digits_len];omega)

theorem V.tail (h : V b x y) : V b x (fun i => (y i).tail) := by
  refine ⟨h.src,h.2.trans (Space.pass (.cond 0 (.seq (.pop 0) (.pop 0)) .skip) h.dst.pack (Lin.num b 4)
    (fun i => ?_))⟩
  dsimp only
  cases y i with
  | nil => exact (no (noChange (digits []))).le (by decide)
  | cons v s => exact yes ((cut true _).thenDo (cut v _))

/-- Both branch programs are fixed. Each needs a bound only on the
subfamily on which its branch is actually executed. -/
theorem V.ite {flag : ι → Bool} (h : V b x (fun i => [flag i]))
    (yes : V (fun i : {i // flag i = true} => b i.val) (fun i => x i) (fun i => y i))
    (no : V (fun i : {i // flag i = false} => b i.val) (fun i => x i) (fun i => y i)) :
    V b x y := by
  obtain ⟨m,p,r⟩ := h.both (V.refl h.src)
  obtain ⟨_,k,q,ru⟩ := yes
  obtain ⟨_,l,v,rv⟩ := no
  refine ⟨h.src,m+k+l,.seq p (.seq (.pop 0) (.cond 0
    (.seq (.pop 0) (.seq (.pop 0) q)) (.seq (.pop 0) (.seq (.pop 0) v)))),
    fun i s => ?_⟩
  rw [Nat.add_mul,Nat.add_mul]
  have a := r i s
  dsimp only at a
  cases e : flag i
  · rw [e] at a
    have a₁ := BRun.cut (a.dst)
    have a₂ := BRun.cut (a₁.dst)
    have a₃ := BRun.cut (a₂.dst)
    exact .seq (a.mono (by omega)) (.seq (a₁.mono (by omega)) (.no rfl
      (.seq (a₂.mono (by omega)) (.seq (a₃.mono (by omega))
      ((rv ⟨i,e⟩ s).mono (by dsimp only;omega))))))
  · rw [e] at a
    have a₁ := BRun.cut (a.dst)
    have a₂ := BRun.cut (a₁.dst)
    have a₃ := BRun.cut (a₂.dst)
    exact .seq (a.mono (by omega)) (.seq (a₁.mono (by omega)) (.yes rfl
      (.seq (a₂.mono (by omega)) (.seq (a₃.mono (by omega))
      ((ru ⟨i,e⟩ s).mono (by dsimp only;omega))))))

theorem V.branch {flag : ι → Bool} (h : V b x (fun i => [flag i]))
    (p : V b x y) (q : V b x z) : V b x (fun i => if flag i then y i else z i) := by
  apply h.ite
  · exact (p.sub Subtype.val).congr fun i => by simp [i.property]
  · exact (q.sub Subtype.val).congr fun i => by simp [i.property]

theorem V.nonempty (h : V b x y) : V b x (fun i => [!(y i).isEmpty]) := by
  exact (h.isEmpty.branch (V.const h.src [false]) (V.const h.src [true])).congr fun i => by
    cases (y i).isEmpty <;> rfl

#print axioms V.isEmpty
#print axioms V.head
#print axioms V.tail
#print axioms V.ite
#print axioms V.branch
#print axioms V.nonempty




variable {ι : Type} {b : ι → ℕ} {x u v : ι → Bits}

/-- Simultaneous fixed-width scan carrying one bit of state. -/
theorem V.bitScan (a : V b x u) (c : V b x v)
    (len : ∀ i, (u i).length = (v i).length) (rule : Add.Rule) (keep cin : Bool) :
    V b x (fun i => Add.out rule keep cin (u i) (v i)) :=
  ⟨a.src, (a.both c).trans (Space.pass (Add.scan rule keep cin)
    (a.dst.duo c.dst) (a.dst.linear 50) (fun i => Add.scanPass rule keep cin _ _ (len i)))⟩

theorem V.modAdd (a : V b x u) (c : V b x v) (len : ∀ i, (u i).length = (v i).length) :
    V b x (fun i => Add.sum false false (u i) (v i)) :=
  a.bitScan c len Add.adder false false

theorem V.replicateBit (a : V b x u) (z : Bool) :
    V b x (fun i => List.replicate (u i).length z) := by
  refine (a.bitScan a (fun _ => rfl) (fun _ _ _ => (z,false)) false false).congr ?_
  intro i
  induction u i with
  | nil => rfl
  | cons c w ih => rw [Add.out_cons, List.length_cons, List.replicate_succ, ih]

theorem V.length (a : V b x u) : V b x (fun i => WG.Gen.un (u i).length) :=
  a.replicateBit true

theorem V.zeroBits (a : V b x u) : V b x (fun i => List.replicate (u i).length false) :=
  a.replicateBit false

#print axioms V.bitScan
#print axioms V.modAdd
#print axioms V.replicateBit
#print axioms V.length
#print axioms V.zeroBits
end FastLaw.TM


