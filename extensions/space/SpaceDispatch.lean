import TreeTape
import LeafTape

namespace FastLaw.TM
open WG.Tape WG.Input WG.Gen
open WG.Valid (valid valid_iff Legal rawPass)

namespace Dispatch

/-- Compute the validation bit and retain the original framed string,
including malformed and empty strings. -/
theorem keep_check :
    Raw List.length (fun z : Bits => digits z) (fun z => valid z :: digits z) := by
  have dup := validate_all.both (F.refl validate_all.src)
  have emit : Raw List.length (fun z : Bits => digits [valid z]) (fun z => [valid z]) :=
    ⟨Case.emit, _, Small.num _ 8, fun z => Case.emit_pass _⟩
  exact dup.trans (emit.keep (fun z => digits z))

def negate : Op := .cond 0 (.seq (.pop 0) (pushAll 0 [false]))
  (.seq (.pop 0) (pushAll 0 [true]))

theorem negate_pass (y : Bool) : Pass negate [!y] [y] 6 := by
  cases y
  · exact WG.Gen.yes ((cut true []).thenDo (literal [false]))
  · exact WG.Gen.no ((cut false []).thenDo (literal [true]))

def reject : Op := .seq (.pop 0) (.seq dropWord (pushAll 0 [false]))

theorem reject_pass (z : Bits) : Pass reject (false :: digits z) [false] (4*z.length+10) :=
  ((cut false _).thenDo ((drop_ok z).thenDo (literal [false]))).le (by simp;omega)

def route (c p : Op) : Op :=
  .seq c (.cond 0 (.seq (.pop 0) (.seq p negate)) reject)

private theorem pass_bound {p : Op} {x y : Bits} {t N : ℕ}
    (r : Pass p x y t) (h : x.length + t ≤ N) :
    BRun N p (init x) (init y) := by
  apply BRun.of_runs (rawPass r)
  intro i
  have := Caps.init (le_refl x.length) i
  omega

theorem all_runs {c p : Op} {L : Case → ℕ} {t : Bits → ℕ}
    (bound : Small Case.pay L)
    (run : ∀ i : Case, BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)]))
    (clock : Small List.length t)
    (check : ∀ z, Pass c (digits z) (valid z :: digits z) (t z)) :
    ∃ K : ℕ, 0 < K ∧ ∀ a : TM.Task,
      BRun ((a.z.length+2)^K) (route c p) (init (digits a.z)) (init [a.y]) := by
  obtain ⟨k,hk⟩ := bound
  have initSize : Fits List.length (fun z : Bits => digits z) := validate_all.src.pack
  have len := Small.self (List.length (α:=Bool))
  have post := (len.add (Small.num _ 2)).pow k
  have other := ((Small.num _ 4).mul len).add (Small.num _ 16)
  obtain ⟨e,he⟩ := ((Small.add initSize clock).add other).add post
  refine ⟨e+1,Nat.succ_pos _,?_⟩
  intro a
  have room := (he a.z).trans (Nat.pow_le_pow_right (by omega : 0 < a.z.length+2) (Nat.le_succ e))
  change (digits a.z).length + t a.z + (4*a.z.length+16) +
    (a.z.length+2)^k ≤ (a.z.length+2)^(e+1) at room
  refine .seq (pass_bound (check a.z) (by omega)) ?_
  cases hv : valid a.z with
  | false =>
    rw [a.no hv]
    exact .no rfl (pass_bound (reject_pass _) (by rw [List.length_cons];omega))
  | true =>
    obtain ⟨i,ez,ey⟩ := a.witness hv
    refine .yes rfl (.seq (pass_bound (cut true _) (by rw [List.length_cons];omega)) ?_)
    rw [ez] at room ⊢
    rw [ey]
    have le : L i ≤ (i.bits.length+2)^k := hk i
    exact .seq ((run i).mono (by omega))
      (pass_bound (negate_pass _) (by simp only [List.length_singleton];omega))

/-- Use the same program's deterministic output to compare two
descriptions of a legal input. This avoids a second decision procedure
as a premise for semantic agreement. -/
theorem correct {q : Op} {K : ℕ}
    (r : ∀ a : TM.Task, BRun ((a.z.length+2)^K) q (init (digits a.z)) (init [a.y]))
    (a : TM.Task) : a.y = true ↔ Accepts a.z := by
  constructor
  · intro h
    rcases a.spec with ⟨_,e⟩ | ⟨i,e,g⟩
    · simp [e] at h
    exact ⟨i.d,i.hd,i.a,i.ha,i.A,e,(Task.journal i).mp (g.symm.trans h)⟩
  · rintro ⟨d,hd,n,hn,A,e,h⟩
    let i : Case := ⟨d,n,hd,hn,A⟩
    obtain ⟨_,u⟩ := (r a).runs
    obtain ⟨_,v⟩ := (r (Task.good i)).runs
    rw [e] at u
    exact (WG.Valid.uniqueTop u v).trans ((Task.journal i).mpr h)

end Dispatch

/-- Turn a program reporting a violation on canonical inputs into one
deciding the journal growth language on every framed bit string. -/
theorem space_dispatch (p : Op) (L : Case → ℕ) (bound : Small Case.pay L)
    (run : ∀ i : Case, BRun (L i) p (init (digits i.bits)) (init [!(Hom.answer i.A)])) :
    ∃ (q : Op) (K : ℕ), 0 < K ∧ ∀ z : Bits, ∃ y : Bool,
      BRun ((z.length+2)^K) q (init (digits z)) (init [y]) ∧ (y = true ↔ Accepts z) := by
  obtain ⟨c,t,size,check⟩ := Dispatch.keep_check
  obtain ⟨K,pos,r⟩ := Dispatch.all_runs bound run size check
  refine ⟨Dispatch.route c p,K,pos,?_⟩
  intro z
  obtain ⟨a,rfl⟩ := Task.exists_input z
  exact ⟨a.y,r a,Dispatch.correct r a⟩

#print axioms Dispatch.keep_check
#print axioms Dispatch.negate_pass
#print axioms Dispatch.reject_pass
#print axioms Dispatch.all_runs
#print axioms Dispatch.correct
#print axioms space_dispatch
end FastLaw.TM
