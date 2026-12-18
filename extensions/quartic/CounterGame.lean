import CounterTree

namespace FastLaw.TM.Search.Game
open WG.Tape WG.Input WG.Gen
open WG.Bin (val val_lt)
variable {I : Type} (G : Game I)

/-- The two children carry the same word. The left child checks this
word, while the right child searches only the strictly smaller words. -/
def splitAtWord (i : I) (v : Bits) :=
  fork true (G.addr i (false :: v)) (G.addr i (true :: v))

def smallerWords (i : I) (v : Bits) :=
  if val v = 0 then tip false
  else G.splitAtWord i (fixed v.length (val v - 1))

def nextCounter (i : I) (s : Bits) :=
  if s.isEmpty then G.splitAtWord i (un (G.size i))
  else if s.headD false then G.smallerWords i s.tail
  else G.finish i s.tail

def counterEdges (b d : ℕ) (x y : Bits) :=
  ∃ i s, G.cost i = b ∧ G.size i = d ∧ (s = [] ∨ s.length = G.size i + 1) ∧
    x = G.addr i s ∧ y = G.nextCounter i s

theorem counter_guesses (i : I) {m : ℕ}
    (checks : ∀ v : Bits, v.length = G.size i →
      LTree (G.counterEdges (G.cost i) (G.size i)) m (G.addr i (false::v)) (G.check i v))
    (n : ℕ) (hn : n < 2^G.size i) :
    ∃ a, LTree (G.counterEdges (G.cost i) (G.size i)) (m+1)
           (G.addr i (true :: fixed (G.size i) n)) a ∧
      (a = true ↔ ∃ k < n, G.check i (fixed (G.size i) k) = true) := by
  have current (w : ℕ) : G.counterEdges (G.cost i) (G.size i)
      (G.addr i (true :: fixed (G.size i) w)) (G.smallerWords i (fixed (G.size i) w)) :=
    ⟨i,_,rfl,rfl,Or.inr (by simp),rfl,rfl⟩
  induction n with
  | zero =>
    have e := current 0
    rw [smallerWords,fixed_exact hn,ite_eq_left rfl] at e
    exact ⟨false,.leaf e,by simp⟩
  | succ n ih =>
    have e := current (n+1)
    rw [smallerWords,fixed_exact hn,ite_eq_right (Nat.succ_ne_zero _),fixed_length,
        Nat.add_sub_cancel,splitAtWord] at e
    obtain ⟨b,t,hb⟩ := ih (by omega)
    refine ⟨_,.node e (checks _ (fixed_length ..)) t,?_⟩
    rw [show ∀ a, gate true a b = (a || b) by intro a;cases a <;> rfl,Bool.or_eq_true,hb]
    constructor
    · rintro (eq|⟨k,hk,eq⟩)
      · exact ⟨n,by omega,eq⟩
      exact ⟨k,by omega,eq⟩
    rintro ⟨k,hk,eq⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · exact Or.inl eq
    exact Or.inr ⟨k,lt,eq⟩

private theorem val_top (n : ℕ) : val (un n) + 1 = 2^n := by
  unfold un
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,WG.Bin.val_high,pow_succ];omega

/-- The entire disjunction, even for the empty word, consumes one frame. -/
theorem counter_root (i : I) {m : ℕ}
    (spec : G.answer i = true ↔ ∃ v, v.length = G.size i ∧ G.check i v = true)
    (checks : ∀ v : Bits, v.length = G.size i →
      LTree (G.counterEdges (G.cost i) (G.size i)) m (G.addr i (false::v)) (G.check i v)) :
    LTree (G.counterEdges (G.cost i) (G.size i)) (m+1) (G.root i) (G.answer i) := by
  let top := un (G.size i)
  have len : top.length = G.size i := List.length_replicate ..
  have e : G.counterEdges (G.cost i) (G.size i) (G.root i)
      (fork true (G.addr i (false :: top)) (G.addr i (true :: top))) :=
    ⟨i,[],rfl,rfl,Or.inl rfl,rfl,rfl⟩
  have count : val top + 1 = 2^G.size i := val_top _
  obtain ⟨b,t,hb⟩ := G.counter_guesses i checks (val top) (by omega)
  rw [← fixed_unique top len rfl] at t
  suffices G.answer i = gate true (G.check i top) b by
    rw [this]
    exact .node e (checks _ len) t
  apply Bool.eq_iff_iff.mpr
  rw [spec,show ∀ a, gate true a b = (a || b) by intro a;cases a <;> rfl,Bool.or_eq_true,hb]
  constructor
  · rintro ⟨v,hv,h⟩
    have bd := val_lt v
    rw [hv] at bd
    by_cases eq : val v = val top
    · rw [fixed_unique v hv eq,← fixed_unique top len rfl] at h
      exact Or.inl h
    exact Or.inr ⟨val v,by omega,by rwa [← fixed_unique v hv rfl]⟩
  rintro (h|⟨k,_,h⟩)
  · exact ⟨_,len,h⟩
  exact ⟨_,fixed_length ..,h⟩

/-- Each round uses at most two pending addresses, independently of
the bit length of the guesses and the size of the search space. -/
theorem counter_build (ok : G.Spec) (i : I) :
    LTree (G.counterEdges (G.cost i) (G.size i)) (2*(G.rank i+1)) (G.root i) (G.answer i) := by
  have main (i : I) (prev : ∀ j, G.rank j < G.rank i →
      LTree (G.counterEdges (G.cost j) (G.size j)) (2*(G.rank j+1)) (G.root j) (G.answer j)) :
      LTree (G.counterEdges (G.cost i) (G.size i)) (2*(G.rank i+1)) (G.root i) (G.answer i) := by
    rw [show 2*(G.rank i+1) = 2*G.rank i+1+1 by omega]
    apply G.counter_root i (ok.1 i)
    intro v hv
    have edge : G.counterEdges (G.cost i) (G.size i) (G.addr i (false::v)) (G.finish i v) :=
      ⟨i,_,rfl,rfl,Or.inr (by simp [hv]),rfl,rfl⟩
    rcases ok.2 i v hv with eq|⟨l,r,cl,cr,sl,sr,pl,pr,fin,vv⟩
    · rw [eq] at edge
      exact .leaf edge
    have left := prev l pl
    have right := prev r pr
    rw [cl,sl] at left
    rw [cr,sr] at right
    rw [fin] at edge
    rw [vv,show (G.answer l && G.answer r) = gate false (G.answer l) (G.answer r)
          by cases G.answer l <;> rfl]
    exact .node edge (left.larger (by omega)) (right.larger (by omega))
  exact (measure G.rank).wf.induction i main

#print axioms counter_guesses
#print axioms counter_root
#print axioms counter_build
end FastLaw.TM.Search.Game
