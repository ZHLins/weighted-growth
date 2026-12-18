import TreeTape

namespace FastLaw.TM.Search
open WG.Tape WG.Gen WG.Input

/-- At each round guess a bit string, then either give a Boolean answer
or require two lower-rank tests. Only the key, never the semantic answer,
is provided to the program. -/
structure Game (I : Type) where
  cost : I → ℕ
  key : I → Bits
  size : I → ℕ
  rank : I → ℕ
  answer : I → Bool
  check : I → Bits → Bool
  finish : I → Bits → Bits

namespace Game
variable {I : Type} (G : Game I)
def addr (i : I) (s : Bits) := duo (G.key i) s
def root (i : I) := G.addr i []
def expand (i : I) (v : Bits) :=
  if v.length = G.size i then G.finish i v
  else fork true (G.addr i (false::v)) (G.addr i (true::v))
def edges (b : ℕ) (x y : Bits) := ∃ i s, G.cost i = b ∧ s.length ≤ G.size i ∧
    x = G.addr i s ∧ y = G.expand i s

def Spec : Prop :=
  (∀ i, G.answer i = true ↔ ∃ v, v.length = G.size i ∧ G.check i v = true) ∧
  (∀ i v, v.length = G.size i →
    G.finish i v = tip (G.check i v) ∨
    ∃ l r, G.cost l = G.cost i ∧ G.cost r = G.cost i ∧
      G.size l = G.size i ∧ G.size r = G.size i ∧
      G.rank l < G.rank i ∧ G.rank r < G.rank i ∧
      G.finish i v = fork false (G.root l) (G.root r) ∧
      G.check i v = (G.answer l && G.answer r))

/-- A binary disjunction tree over all suffixes. Bits are prepended. -/
theorem guess (i : I) {m : ℕ}
    (endpoints : ∀ v : Bits, v.length = G.size i →
      Tree (G.edges (G.cost i)) m (G.addr i v) (G.check i v))
    (n : ℕ) (s : Bits) (hs : s.length + n = G.size i) :
    ∃ a, Tree (G.edges (G.cost i)) (m+n) (G.addr i s) a ∧
      (a = true ↔ ∃ w : Bits, w.length = n ∧ G.check i (w++s) = true) := by
  induction n generalizing s with
  | zero =>
    refine ⟨_,endpoints s (by omega),?_⟩
    simp
  | succ n ih =>
    obtain ⟨a,A,ha⟩ := ih (false::s) (by simp;omega)
    obtain ⟨b,B,hb⟩ := ih (true::s) (by simp;omega)
    have e : G.edges (G.cost i) (G.addr i s)
        (fork true (G.addr i (false::s)) (G.addr i (true::s))) :=
      ⟨i,s,rfl,by omega,rfl,by simp [expand,show s.length ≠ G.size i by omega]⟩
    refine ⟨_,Tree.node e A B,?_⟩
    rw [show gate true a b = (a || b) by cases a <;> rfl,Bool.or_eq_true,ha,hb]
    constructor
    · rintro (⟨w,hw,h⟩|⟨w,hw,h⟩)
      · exact ⟨w++[false],by simp [hw],by simpa using h⟩
      exact ⟨w++[true],by simp [hw],by simpa using h⟩
    rintro ⟨w,hw,h⟩
    have nz : w ≠ [] := by intro e; simp [e] at hw
    have eq := List.dropLast_append_getLast nz
    rw [←eq,List.append_assoc] at h
    cases e : w.getLast nz
    · exact Or.inl ⟨w.dropLast,by simp [hw],by simpa [e] using h⟩
    exact Or.inr ⟨w.dropLast,by simp [hw],by simpa [e] using h⟩

def depth (i : I) := (G.rank i+1)*(G.size i+1)
theorem build (ok : G.Spec) (i : I) :
    Tree (G.edges (G.cost i)) (G.depth i) (G.root i) (G.answer i) := by
  have main (i : I) (prev : ∀ j, G.rank j < G.rank i →
      Tree (G.edges (G.cost j)) (G.depth j) (G.root j) (G.answer j)) :
      Tree (G.edges (G.cost i)) (G.depth i) (G.root i) (G.answer i) := by
    let m := G.rank i * (G.size i+1)
    have e (v : Bits) (hv : v.length = G.size i) :
        Tree (G.edges (G.cost i)) (m+1) (G.addr i v) (G.check i v) := by
      have edge : G.edges (G.cost i) (G.addr i v) (G.finish i v) :=
        ⟨i,v,rfl,hv.le,rfl,by rw [expand,ite_eq_left hv]⟩
      rcases ok.2 i v hv with eq|⟨l,r,cl,cr,sl,sr,pl,pr,fin,val⟩
      · rw [eq] at edge
        exact .leaf edge
      have left := prev l pl
      have right := prev r pr
      rw [cl] at left
      rw [cr] at right
      rw [fin] at edge
      rw [val,show (G.answer l && G.answer r) = gate false (G.answer l) (G.answer r)
            by cases G.answer l <;> rfl]
      exact .node edge
        (left.larger (show G.depth l ≤ m by rw [depth,sl];exact Nat.mul_le_mul_right _ pl))
        (right.larger (show G.depth r ≤ m by rw [depth,sr];exact Nat.mul_le_mul_right _ pr))
    obtain ⟨a,tr,h⟩ := G.guess i e (G.size i) [] (by simp)
    simp only [List.append_nil] at h
    rw [show G.depth i = m+1+G.size i by unfold depth m;rw [Nat.succ_mul];omega,
        ← Bool.eq_iff_iff.mpr (h.trans (ok.1 i).symm)]
    exact tr
  exact (measure G.rank).wf.induction i main

#print axioms guess
#print axioms build
end Game
end FastLaw.TM.Search
