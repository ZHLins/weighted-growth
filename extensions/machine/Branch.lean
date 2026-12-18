import Pairing

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen
variable {ι : Type} {b : ι → ℕ} {x y z : ι → Bits}

theorem F.isEmpty (h : F b x y) : F b x (fun i => [(y i).isEmpty]) := by
  refine ⟨h.src,h.2.trans ⟨.cond 0 (answer false) (answer true),_,h.dst.linear 16,fun i => ?_⟩⟩
  dsimp only
  cases y i with
  | nil => exact (no (answer_ok true [])).le (by decide)
  | cons v s => exact (yes (answer_ok false (v::s))).le (by simp [digits_len];omega)

theorem F.head (h : F b x y) : F b x (fun i => [(y i).headD false]) := by
  refine ⟨h.src,h.2.trans ⟨.cond 0 (.seq (.pop 0)
    (.cond 0 (.seq (.pop 0) (answer true)) (.seq (.pop 0) (answer false))))
    (answer false),_,h.dst.linear 20,fun i => ?_⟩⟩
  dsimp only
  cases y i with
  | nil => exact (no (answer_ok false [])).le (by decide)
  | cons v s =>
    cases v
    · exact (yes ((cut true _).thenDo (no ((cut false _).thenDo (answer_ok false s))))).le
        (by simp [digits_len];omega)
    · exact (yes ((cut true _).thenDo (yes ((cut true _).thenDo (answer_ok true s))))).le
        (by simp [digits_len];omega)

theorem F.tail (h : F b x y) : F b x (fun i => (y i).tail) := by
  refine ⟨h.src,h.2.trans ⟨.cond 0 (.seq (.pop 0) (.pop 0)) .skip,_,Small.num b 4,
    fun i => ?_⟩⟩
  dsimp only
  cases y i with
  | nil => exact (no (noChange (digits []))).le (by decide)
  | cons v s => exact yes ((cut true _).thenDo (cut v _))

/-- Both branch programs are fixed. Each needs a bound only on the
subfamily on which its branch is actually executed. -/
theorem F.ite {flag : ι → Bool} (h : F b x (fun i => [flag i]))
    (yes : F (fun i : {i // flag i = true} => b i.val) (fun i => x i) (fun i => y i))
    (no : F (fun i : {i // flag i = false} => b i.val) (fun i => x i) (fun i => y i)) :
    F b x y := by
  obtain ⟨p,t,le,r⟩ := h.both (F.refl h.src)
  obtain ⟨_,q,u,⟨k,ku⟩,ru⟩ := yes
  obtain ⟨_,v,w,⟨l,lw⟩,rw⟩ := no
  have major (m : ℕ) : Small b (fun i => (b i+2)^m) := ⟨m,fun _ => le_rfl⟩
  refine ⟨h.src,.seq p (.seq (.pop 0) (.cond 0
    (.seq (.pop 0) (.seq (.pop 0) q)) (.seq (.pop 0) (.seq (.pop 0) v)))),
    _,((le.add (major k)).add (major l)).add (Small.num b 8),fun i => ?_⟩
  have a := r i
  dsimp only at a ⊢
  cases e : flag i
  · rw [e] at a
    have bnd : w ⟨i,e⟩ ≤ (b i+2)^l := lw ⟨i,e⟩
    exact (a.thenDo ((cut true _).thenDo (WG.Gen.no
      ((cut false _).thenDo ((cut false _).thenDo (rw ⟨i,e⟩)))))).le (by omega)
  · rw [e] at a
    have bnd : u ⟨i,e⟩ ≤ (b i+2)^k := ku ⟨i,e⟩
    exact (a.thenDo ((cut true _).thenDo (WG.Gen.yes
      ((cut true _).thenDo ((cut false _).thenDo (ru ⟨i,e⟩)))))).le (by omega)

theorem F.branch {flag : ι → Bool} (h : F b x (fun i => [flag i]))
    (p : F b x y) (q : F b x z) : F b x (fun i => if flag i then y i else z i) := by
  apply h.ite
  · exact (p.sub Subtype.val).congr fun i => by simp [i.property]
  · exact (q.sub Subtype.val).congr fun i => by simp [i.property]

theorem F.nonempty (h : F b x y) : F b x (fun i => [!(y i).isEmpty]) := by
  exact (h.isEmpty.branch (F.const h.src [false]) (F.const h.src [true])).congr fun i => by
    cases (y i).isEmpty <;> rfl

#print axioms F.isEmpty
#print axioms F.head
#print axioms F.tail
#print axioms F.ite
#print axioms F.branch
#print axioms F.nonempty
end FastLaw.TM
