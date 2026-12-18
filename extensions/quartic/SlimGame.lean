import Thin

namespace FastLaw.TM.Slim
open FastLaw.TM.Search (Game fork tip)
open WG.Tape WG.Input WG.Gen FastLaw.Residue Hom

/-- One modulus and one positive-word target. The two size inequalities
are invariants derived from the input. -/
structure Goal where
  data : Case
  q : ℕ
  lo : 2 ≤ q
  hi : q ≤ limit data
  k : ℕ
  ok : k ≤ 6*data.d^3
  X : Mat (ZMod q) data.d

abbrev Idx := Case ⊕ Goal
def packet (i : Case) := i.d*i.d*i.thin
def count (i : Case) := i.slots + (packet i + packet i)
def code (r : Goal) := duo (fixed r.data.thin r.q)
  (duo (un r.k) (zmcode r.data.thin r.X))
def key : Idx → Bits
  | .inl i => duo i.bits []
  | .inr r => duo r.data.bits (code r)
def data : Idx → Case
  | .inl i => i
  | .inr r => r.data
def rank : Idx → ℕ
  | .inl i => 6*i.d^3+1
  | .inr r => r.k
def accept : Idx → Bool
  | .inl i => !(Hom.answer i.A)
  | .inr r =>
    let _ := nonzero r.lo
    reach (gen r.data r.q) r.k r.X

def bitsQ (i : Case) (v : Bits) := v.take i.slots
def chosen (i : Case) (v : Bits) := i.modulus (bitsQ i v)
def first (i : Case) (q : ℕ) (v : Bits) :=
  draw i.d q i.thin ((v.drop i.slots).take (packet i))
def second (i : Case) (q : ℕ) (v : Bits) :=
  draw i.d q i.thin ((v.drop i.slots).drop (packet i))

def down (i : Case) (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ limit i)
    (k : ℕ) (h : k ≤ 6*i.d^3) (X : Mat (ZMod q) i.d) :=
  Sum.inr (α:=Case) (Goal.mk i q lo hi k h X)
def startChild (i : Case) (v : Bits) (X : Mat (ZMod (chosen i v)) i.d) :=
  down i (chosen i v) (i.mod_lower _) (i.mod_upper _) (6*i.d^3) le_rfl X
def child (r : Goal) (X : Mat (ZMod r.q) r.data.d) :=
  down r.data r.q r.lo r.hi (r.k-1) ((Nat.sub_le ..).trans r.ok) X

def test (i : Case) (v : Bits) :=
  let X := first i (chosen i v) v
  let Y := second i (chosen i v) v
  decide ((compact X Y).1 ≠ (compact X Y).2)
def factor (r : Goal) (v : Bits) :=
  let X := first r.data r.q v
  let Y := second r.data r.q v
  decide (X = r.X) || decide (X * Y = r.X)

def check : Idx → Bits → Bool
  | .inl i,v => test i v &&
      (accept (startChild i v (first i (chosen i v) v)) &&
       accept (startChild i v (second i (chosen i v) v)))
  | .inr r,v => if r.k = 0 then accept (.inr r)
      else factor r v && (accept (child r (first r.data r.q v)) &&
        accept (child r (second r.data r.q v)))

def join (flag : Bool) (l r : Idx) :=
  if flag then fork false (duo (key l) []) (duo (key r) []) else tip false
def finishNode : Idx → Bits → Bits
  | .inl i,v => join (test i v) (startChild i v (first i (chosen i v) v))
        (startChild i v (second i (chosen i v) v))
  | .inr r,v => if r.k = 0 then tip (accept (.inr r)) else
        join (factor r v) (child r (first r.data r.q v)) (child r (second r.data r.q v))

def game : Game Idx :=
  ⟨fun a => (data a).budget,key,fun a => count (data a),rank,accept,check,finishNode⟩

theorem leaves (j : Idx) (v : Bits) :
    game.finish j v = tip (game.check j v) ∨
    ∃ l r, game.cost l = game.cost j ∧ game.cost r = game.cost j ∧
      game.size l = game.size j ∧ game.size r = game.size j ∧
      game.rank l < game.rank j ∧ game.rank r < game.rank j ∧
      game.finish j v = fork false (game.root l) (game.root r) ∧
      game.check j v = (game.answer l && game.answer r) := by
  cases j with
  | inl i =>
    dsimp only [game]
    cases e : test i v
    · left; simp [finishNode,check,e,join]
    right
    refine ⟨startChild i v (first i (chosen i v) v), startChild i v (second i (chosen i v) v),
      rfl,rfl,rfl,rfl,Nat.lt_succ_self _,Nat.lt_succ_self _,?_,?_⟩
    · rw [finishNode,e]; rfl
    rw [check,e,Bool.true_and]
  | inr r =>
    dsimp only [game]
    by_cases z : r.k = 0
    · left; simp [finishNode,check,z]
    cases e : factor r v
    · left; simp [finishNode,check,z,e,join]
    have lt : r.k-1 < r.k := by omega
    right
    refine ⟨child r (first r.data r.q v),child r (second r.data r.q v),
      rfl,rfl,rfl,rfl,lt,lt,?_,?_⟩
    · rw [finishNode,ite_eq_right z,e]; rfl
    rw [check,ite_eq_right z,e,Bool.true_and]

#print axioms leaves
end FastLaw.TM.Slim

namespace FastLaw.TM.Slim
open FastLaw.TM.Search (Game fork tip)
open WG.Tape FastLaw.Residue Hom

theorem triplet (i : Case) (q : ℕ) (lo : 2 ≤ q) (hi : q ≤ limit i)
    (X Y : Mat (ZMod q) i.d) :
    ∃ v : Bits, v.length = count i ∧ chosen i v = q ∧
      first i q v = X ∧ second i q v = Y := by
  obtain ⟨s,hs,eq⟩ := i.mod_onto q lo hi
  obtain ⟨a,ha,hx⟩ := draw_onto i.d q i.thin lo (i.thin_ok _ hi) X
  obtain ⟨b,hb,hy⟩ := draw_onto i.d q i.thin lo (i.thin_ok _ hi) Y
  change a.length = packet i at ha
  change b.length = packet i at hb
  refine ⟨s++(a++b),by simp only [List.length_append,hs,ha,hb,count],?_,?_,?_⟩
  · rwa [chosen,bitsQ,←hs,List.take_left]
  · rwa [first,←hs,List.drop_left,←ha,List.take_left]
  rwa [second,←hs,List.drop_left,←ha,List.drop_left]

def good (i : Case) (m : ℕ) [NeZero m] (X Y : Mat (ZMod m) i.d) :=
  compact_bad i m X Y ∧ reach (gen i m) (6*i.d^3) X = true ∧
    reach (gen i m) (6*i.d^3) Y = true

theorem at_good (i : Case) (m : ℕ) [NeZero m] (h : m ≤ limit i) :
    At i m ↔ ∃ X Y, good i m X Y := by
  simp only [At,walk_cutoff i h,State.ret.injEq,and_true,good]
  exact exists_congr fun _ => exists_congr fun _ => by tauto

theorem found (i : Case) (v : Bits) :
    check (.inl i) v = true ↔
    @good i (chosen i v) (nonzero (i.mod_lower _))
      (first i (chosen i v) v) (second i (chosen i v) v) := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,test,decide_eq_true_iff]
  rfl

theorem top_iff (i : Case) :
    accept (.inl i) = true ↔ ∃ v : Bits, v.length = count i ∧ check (.inl i) v = true := by
  rw [accept,Bool.not_eq_true']
  constructor
  · intro no
    obtain ⟨m,lo,hi,h⟩ := hit_complete i no
    let _ := nonzero lo
    obtain ⟨X,Y,g⟩ := (at_good i m hi).mp h
    obtain ⟨v,len,eq,hx,hy⟩ := triplet i m lo hi X Y
    refine ⟨v,len,(found i v).mpr ?_⟩
    subst m
    rw [hx,hy]
    exact g
  rintro ⟨v,_,e⟩
  have lo : 2 ≤ chosen i v := i.mod_lower _
  have hi : chosen i v ≤ limit i := i.mod_upper _
  let _ := nonzero lo
  exact hit_sound i ⟨_,lo,hi,(at_good i _ hi).mpr ⟨_,_,(found i v).mp e⟩⟩

theorem via {q : ℕ} [NeZero q] (i : Case) {m : ℕ} (pos : m ≠ 0)
    (X : Mat (ZMod q) i.d) :
    reach (gen i q) m X = true ↔
      ∃ U V, (U = X ∨ U*V = X) ∧ reach (gen i q) (m-1) U = true ∧
        reach (gen i q) (m-1) V = true := by
  cases m with
  | zero => contradiction
  | succ k =>
    rw [reach_succ,Nat.succ_sub_one]
    constructor
    · rintro (h|⟨u,v,e,a,b⟩)
      · exact ⟨X,X,Or.inl rfl,h,h⟩
      exact ⟨u,v,Or.inr e,a,b⟩
    rintro ⟨u,v,e,a,b⟩
    rcases e with rfl|eq
    · exact Or.inl a
    exact Or.inr ⟨_,_,eq,a,b⟩

theorem request_iff (r : Goal) :
    accept (.inr r) = true ↔ ∃ v : Bits, v.length = count r.data ∧ check (.inr r) v = true := by
  by_cases z : r.k = 0
  · simp only [check,z,ite_true]
    exact ⟨fun h => ⟨List.replicate _ false,List.length_replicate,h⟩,fun ⟨_,_,e⟩ => e⟩
  let _ := nonzero r.lo
  rw [accept,via r.data z]
  simp only [check,ite_eq_right z,factor,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨U,V,e,a,b⟩
    obtain ⟨v,len,_,hu,hv⟩ := triplet r.data r.q r.lo r.hi U V
    refine ⟨v,len,?_⟩
    rw [hu,hv]
    exact ⟨e,a,b⟩
  rintro ⟨v,_,e,a,b⟩
  exact ⟨_,_,e,a,b⟩

theorem correct : game.Spec := by
  refine ⟨?_,fun j v _ => leaves j v⟩
  rintro (i|r)
  · exact top_iff i
  exact request_iff r

#print axioms triplet
#print axioms at_good
#print axioms found
#print axioms top_iff
#print axioms via
#print axioms request_iff
#print axioms correct
end FastLaw.TM.Slim
