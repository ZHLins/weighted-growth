import QuarticHardware
import VPair

namespace FastLaw.TM.Dispatch
open WG.Tape WG.Input WG.Valid WG.Gen

theorem keep_valid (test : V fourth (id : Bits → Bits) (fun z => [valid z])) :
    Space fourth (fun z => digits z) (fun z => valid z :: digits z) := by
  have dup := test.both (V.refl test.src)
  have emit : Space fourth (fun z => digits [valid z]) (fun z => [valid z]) :=
    Space.pass Case.emit test.dst.pack (Lin.num _ 8) (fun _ => Case.emit_pass _)
  exact dup.trans (emit.keep test.src.pack)

private theorem passed {p : Op} {x y : Bits} {t N : ℕ}
    (r : Pass p x y t) (h : x.length + t ≤ N) :
    BRun N p (init x) (init y) := by
  simpa only [List.append_nil] using
    (Search.bounded_pass (L:=N) r [] (by simpa using h))

/-- Agreement for different descriptions of a legal input follows from
the determinism of this very program. -/
theorem positive_iff {p : Op} {L : Case → ℕ}
    (run : ∀ i : Case, BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)]))
    (i : Case) : Hom.answer i.A = true ↔ Accepts i.bits := by
  refine ⟨fun h => ⟨i.d,i.hd,i.a,i.ha,i.A,rfl,(Task.journal i).mp h⟩,?_⟩
  rintro ⟨d,hd,a,ha,A,e,h⟩
  let j : Case := ⟨d,a,hd,ha,A⟩
  obtain ⟨_,u⟩ := (run i).runs
  obtain ⟨_,v⟩ := (run j).runs
  change i.bits = j.bits at e
  rw [e] at u
  have eq : (!Hom.answer i.A) = (!Hom.answer j.A) := uniqueTop u v
  have t := eq.trans (congrArg Bool.not ((Task.journal j).mpr h))
  cases e : Hom.answer i.A <;> simp [e] at t ⊢

/-- Validate before decoding unbounded numerical fields. All stages are
charged to the length of the same input, including the rejection path. -/
theorem quartic_runs_shown (test : V fourth (id : Bits → Bits) (fun z => [valid z]))
    {p : Op} {L : Case → ℕ} (bound : Lin Case.budget L)
    (run : ∀ i : Case, BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)])) :
    ∃ (c : Op) (C : ℕ), (∀ z, ∃ n, Runs c (init (digits z)) (init (valid z :: digits z)) n) ∧
      ∀ z : Bits, ∃ y : Bool, BRun (C*fourth z) (route c p) (init (digits z)) (init [y]) ∧ (y = true ↔ Accepts z) := by
  obtain ⟨k,hk⟩ := bound
  obtain ⟨l,c,hc⟩ := keep_valid test
  have initial (z : Bits) : BRun (l*(fourth z+1)) c (init (digits z))
      (init (valid z :: digits z)) := by
    simpa only [List.append_nil,List.length_nil,Nat.add_zero] using hc z []
  refine ⟨c,2*l+2*k+20,fun z => (initial z).runs,fun z => ?_⟩
  have pos : z.length + 1 ≤ fourth z := Nat.le_self_pow (by decide : 4 ≠ 0) _
  have a := initial z
  have big : l*(fourth z+1)+k*(fourth z+1)+6*z.length+14 ≤ (2*l+2*k+20)*fourth z := by
    have ll := Nat.le_mul_of_pos_right l (show 0 < fourth z by omega)
    have kk := Nat.le_mul_of_pos_right k (show 0 < fourth z by omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega
  cases hv : valid z with
  | false =>
    rw [hv] at a
    refine ⟨false,.seq (a.mono (by omega)) (.no rfl
      (passed (reject_pass _) (by rw [List.length_cons,digits_len];omega))),?_⟩
    refine ⟨by simp,?_⟩
    rintro ⟨d,hd,n,hn,A,e,_⟩
    have yes := (valid_iff z).mpr ⟨d,hd,n,hn,A,e⟩
    simp [hv] at yes
  | true =>
    rw [hv] at a
    obtain ⟨d,hd,n,hn,A,e⟩ := (valid_iff _).mp hv
    let i : Case := ⟨d,n,hd,hn,A⟩
    change z = i.bits at e
    refine ⟨Hom.answer i.A,.seq (a.mono (by omega)) (.yes rfl (.seq
      (passed (cut true _) (by rw [List.length_cons,digits_len];omega)) ?_)),?_⟩
    · have le : L i ≤ k*(fourth i.bits+1) := hk i
      rw [e] at big ⊢
      exact .seq ((run i).mono (by omega))
        (passed (negate_pass _) (by rw [List.length_singleton];omega))
    rw [e]
    exact positive_iff run i

theorem quartic_runs (test : V fourth (id : Bits → Bits) (fun z => [valid z]))
    {p : Op} {L : Case → ℕ} (bound : Lin Case.budget L)
    (run : ∀ i : Case, BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)])) :
    ∃ (q : Op) (C : ℕ), ∀ z : Bits, ∃ y : Bool,
      BRun (C*fourth z) q (init (digits z)) (init [y]) ∧ (y = true ↔ Accepts z) := by
  obtain ⟨c,C,_,a⟩ := quartic_runs_shown test bound run
  exact ⟨route c p,C,a⟩

#print axioms keep_valid
#print axioms quartic_runs_shown
#print axioms positive_iff
#print axioms quartic_runs
end FastLaw.TM.Dispatch
