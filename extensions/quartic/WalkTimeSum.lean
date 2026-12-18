import WalkTime

namespace FastLaw.TM.Search.Game
open WG.Tape WG.Input WG.Gen
open WG.Bin (val val_lt)

variable {I : Type} (G : Game I) {p : Op} {W P : ℕ} {i : I}

def Reject (p : Op) (i : I) (n : ℕ) : Prop :=
  ∀ s, Trail p (call (G.root i) ++ s) (ret false ++ s) n

def RejectCheck (p : Op) (i : I) (v : Bits) (n : ℕ) : Prop :=
  ∀ s, Trail p (call (G.addr i (false::v)) ++ s) (ret false ++ s) n

theorem reject_bit (ok : G.Spec) (neg : G.answer i = false)
    (v : Bits) (hv : v.length = G.size i) : G.check i v = false :=
  Bool.eq_false_iff.mpr fun b => Bool.false_ne_true
    (neg.symm.trans ((ok.1 i).mpr ⟨v,hv,b⟩))

theorem charge_round (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    {v x : Bits} {n : ℕ}
    (e : G.counterEdges (G.cost i) (G.size i) x (G.splitAtWord i v))
    (localCost : G.RejectCheck p i v n) (s : Bits) :
    Trail p (call x ++ s) (call (G.addr i (true::v)) ++ s) n :=
  (((Trail.node h e s).join (localCost _)).join
    (Trail.back p false true _ s)).less (by omega)

theorem charge_tail (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    (price : ℕ → ℕ) (charge : ∀ v, v.length = G.size i → G.RejectCheck p i v (price (val v)))
    (s : Bits) (n : ℕ) (hn : n < 2^G.size i) :
    Trail p (call (G.addr i (true :: fixed (G.size i) n)) ++ s) (ret false ++ s)
      (∑ k ∈ Finset.range n, price k) := by
  have current (w : ℕ) : G.counterEdges (G.cost i) (G.size i)
      (G.addr i (true :: fixed (G.size i) w)) (G.smallerWords i (fixed (G.size i) w)) :=
    ⟨i,_,rfl,rfl,Or.inr (by simp),rfl,rfl⟩
  induction n with
  | zero =>
    have e := current 0
    rw [smallerWords,fixed_exact hn,ite_eq_left rfl] at e
    exact (Trail.leaf h e s).less (by simp)
  | succ n ih =>
    have e := current (n+1)
    rw [smallerWords,fixed_exact hn,ite_eq_right (Nat.succ_ne_zero _),fixed_length,
        Nat.add_sub_cancel] at e
    have u := G.charge_round h e (charge _ (fixed_length ..)) s
    rw [fixed_exact (show n < 2^G.size i by omega)] at u
    rw [Finset.sum_range_succ,add_comm _ (price n)]
    exact u.join (ih (by omega))

theorem charge_root (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    (price : ℕ → ℕ) (charge : ∀ v, v.length = G.size i → G.RejectCheck p i v (price (val v))) :
    G.Reject p i (∑ k ∈ Finset.range (2^G.size i), price k) := by
  intro s
  let top := un (G.size i)
  have len : top.length = G.size i := List.length_replicate ..
  have count : val top + 1 = 2^G.size i := by
    suffices ∀ m, val (un m) + 1 = 2^m from this _
    intro m
    unfold un
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,WG.Bin.val_high,pow_succ];omega
  have e : G.counterEdges (G.cost i) (G.size i) (G.root i) (G.splitAtWord i top) :=
    ⟨i,[],rfl,rfl,Or.inl rfl,rfl,rfl⟩
  have t := G.charge_tail h price charge s (val top) (by omega)
  rw [← fixed_unique top len rfl] at t
  rw [← count,Finset.sum_range_succ,add_comm]
  exact (G.charge_round h e (charge top len) s).join t

/-- There is no memoization in the interpreter. Distinct bit strings
making the same subcall can therefore be charged separately. -/
theorem charge_many (ok : G.Spec) (neg : G.answer i = false)
    (h : Serves p W P (G.counterEdges (G.cost i) (G.size i))) {m k : ℕ}
    (f : Fin m → Bits) (inj : Function.Injective f) (len : ∀ j, (f j).length = G.size i)
    (cost : ∀ j, G.RejectCheck p i (f j) k) : G.Reject p i (m*k) := by
  let g := fun j => val (f j)
  let S := Finset.univ.image g
  let price := fun n => if n ∈ S then k else 0
  have same (v : Bits) (hv : v.length = G.size i) (j : Fin m) (e : g j = val v) :
      v = f j := (fixed_unique v hv e.symm).trans (fixed_unique _ (len j) rfl).symm
  have gl : Function.Injective g := fun a b eq => inj (same _ (len a) b eq.symm)
  have sub : S ⊆ Finset.range (2^G.size i) := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (by rw [← len j];exact val_lt _)
  have bound : (∑ n ∈ Finset.range (2^G.size i), price n) = m*k := by
    change (∑ n ∈ Finset.range (2^G.size i), if n ∈ S then k else 0) = _
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,
        Finset.sum_const,Finset.card_image_of_injective _ gl,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul]
  rw [← bound]
  apply G.charge_root h
  intro v hv
  dsimp only [price]
  split
  · rename_i a
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp a
    rw [same v hv j e]
    exact cost j
  have u := G.check_tree ok i v hv
  rw [G.reject_bit ok neg v hv] at u
  exact u.trace h

/-- A failed conjunction must actually execute a failed child. If the
left child succeeds the right child is executed. -/
theorem charge_and (ok : G.Spec) (neg : G.answer i = false)
    (h : Serves p W P (G.counterEdges (G.cost i) (G.size i)))
    {v : Bits} (hv : v.length = G.size i) (l r : I)
    (cl : G.cost l = G.cost i) (sl : G.size l = G.size i)
    (edge : G.finish i v = fork false (G.root l) (G.root r))
    (check : G.check i v = (G.answer l && G.answer r))
    {k : ℕ} (left : G.answer l = false → G.Reject p l k)
    (right : G.answer r = false → G.Reject p r k) : G.RejectCheck p i v k := by
  intro s
  have e : G.counterEdges (G.cost i) (G.size i) (G.addr i (false::v)) (G.finish i v) :=
    ⟨i,_,rfl,rfl,Or.inr (by simp [hv]),rfl,rfl⟩
  rw [edge] at e
  have start := Trail.node h e s
  cases u : G.answer l with
  | false =>
    exact ((start.join (left u _)).join (Trail.back p false false _ s)).less (by omega)
  | true =>
    have q := G.reject_bit ok neg v hv
    rw [check,u,Bool.true_and] at q
    have a := G.counter_build ok l
    rw [u,cl,sl] at a
    have first := (start.join (a.trace h _)).join (Trail.back p true false _ s)
    exact (first.join (right q s)).less (by omega)

#print axioms charge_tail
#print axioms charge_root
#print axioms charge_many
#print axioms charge_and
end FastLaw.TM.Search.Game
