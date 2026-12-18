import PolySpace

namespace FastLaw.TM.Div.Tight

open WG.Tape WG.Input
open WG.Bin (val)
local infixr:65 " ~~ " => Op.seq

-- Restate the private execution traces for the start, bit step and close.
-- Only a single bit step is charged at a time.
private theorem protectedPass {p : Op} {a b : Bits} {n : ℕ}
    (h : Pass p a b n) (t u v : Bits) :
    Runs (lift (lift p)) (box (a++t) u v [] [] [] [] []) (box (b++t) u v [] [] [] [] []) n := by
  have eq (z : Bits) : insertTape u (insertTape v (init z)) = box z u v [] [] [] [] [] := by
    funext i
    match i with
    | 0 | 1 | 2 => rfl
    | i+3 => simp [insertTape,init,put,box,Function.update]
  have a := ((h t).shift v).shift u
  rw [eq,eq] at a
  exact a

private def frame (d t xs : Bits) (p : Bits × Bits) : Store :=
  box ((digits p.2 ++ digits d) ++ t) (digits xs) (digits p.1) [] [] [] [] []

private theorem body_run (d t xs : Bits) (p : Bits × Bits) (b : Bool)
    (hd : 0 < d.length) (hr : p.2.length = d.length) :
    Runs body (frame d t (b::xs) p) (frame d t xs (feed d p b)) (500*(d.length+1)) := by
  have q := protectedPass (stepPass d p.2 b hd hr) t (digits xs) (digits p.1)
  rw [List.cons_append] at q
  let c := Sub.ok (shifted p.2 b) d
  let z := Sub.residue (shifted p.2 b) d
  have s : Runs (grab 0 (fun v => insertBit 2 v))
      (box (c::((digits z ++ digits d) ++ t)) (digits xs) (digits p.1) [] [] [] [] [])
      (frame d t xs (feed d p b)) 6 :=
    grab0 (n:=3) ((atop2 c).seq (atop2 true))
  have r := grab1 (v:=b) (k:=fun a => lift (lift (step a)) ~~ grab 0 (fun v => insertBit 2 v))
    (q.seq s)
  exact ((discard1 true).seq r).le (by omega)

private theorem start_run (x d t : Bits) (h : x.length = d.length) :
    Runs start (init ((digits x ++ digits d) ++ t))
      (frame d t x.reverse ([],Sub.diff d d)) (280*(d.length+1)) := by
  rw [initial,List.append_assoc]
  have p := send01 (a:=digits d ++ t) (b:=[]) (c:=[]) (d:=[]) (e:=[]) (f:=[]) (g:=[]) (h:=[]) x
  rw [List.append_nil] at p
  have q := protectedPass (blankPass d) t (digits x.reverse) (digits [])
  exact (p.seq ((atop2 false).seq q)).le (by omega)

private theorem close_run (d t : Bits) (p : Bits × Bits)
    (hq : p.1.length = d.length) (hr : p.2.length = d.length) :
    Runs close (frame d t [] p) (init ((digits p.1 ++ digits p.2) ++ t))
      (80*(d.length+1)) := by
  have q := send21 (a:=(digits p.2 ++ digits d) ++ t) (b:=[]) (c:=[]) (d:=[])
    (e:=[]) (f:=[]) (g:=[]) (h:=[]) p.1
  rw [List.append_nil,List.append_nil] at q
  have r := send10 (a:=(digits p.2 ++ digits d) ++ t) (b:=[]) (c:=[]) (d:=[])
    (e:=[]) (f:=[]) (g:=[]) (h:=[]) p.1.reverse
  rw [List.append_nil,List.reverse_reverse,List.length_reverse] at r
  have s := (((drop_ok d).dipWord p.2).dipWord p.1) t
  rw [List.append_nil,List.append_assoc (digits p.1) (digits p.2 ++ digits d),initial] at s
  exact ((discard1 false).seq (q.seq (r.seq s))).le (by omega)


private theorem frame_bound (d t xs : Bits) (p : Bits × Bits)
    (hr : p.2.length = d.length) (hc : xs.length+p.1.length ≤ d.length) :
    Caps (4*(d.length+1)+t.length) (frame d t xs p) := by
  intro j
  match j with
  | 0 | 1 | 2 => simp [frame,box,digits_len]; omega
  | j+3 => simp [frame,box]

private theorem loop_bounded (d t xs : Bits) (p : Bits × Bits)
    (hd : 0 < d.length) (hr : p.2.length = d.length) (hc : xs.length+p.1.length ≤ d.length) :
    BRun (510*(d.length+1)+t.length) (.loop 1 body) (frame d t xs p)
      (frame d t [] (xs.foldl (feed d) p)) := by
  induction xs generalizing p with
  | nil =>
    exact .stop rfl ((frame_bound _ _ _ _ hr hc).mono (by omega))
  | cons b xs ih =>
    have len : (feed d p b).2.length = d.length := by
      change (Sub.residue (shifted p.2 b) d).length = _
      rw [Sub.residue_length,shift_length _ _ (by omega),hr]
    have cnt : xs.length + (feed d p b).1.length ≤ d.length := by
      simp only [feed,List.length_cons] at hc ⊢
      omega
    apply BRun.more (i:=1) rfl _ (ih _ len cnt)
    exact .of_runs (body_run d t xs p b hd hr) (fun j => by
      have := frame_bound d t _ _ hr hc j
      omega)

/-- Linear space for long division, for every suffix. No time allowance
for completed bit steps is carried into the next one. -/
theorem bounded (x d t : Bits) (h : x.length = d.length) (hd : 0 < val d) :
    BRun (510*(d.length+1)+t.length) program (init ((digits x ++ digits d) ++ t))
      (init ((digits (divide x d).1 ++ digits (divide x d).2) ++ t)) := by
  have pos : 0 < d.length := by
    cases d with
    | nil => exact False.elim (Nat.lt_irrefl 0 hd)
    | cons b d => exact Nat.succ_pos _
  have u := start_run x d t h
  have v := loop_bounded d t x.reverse ([],Sub.diff d d) pos (Sub.diff_length d d)
    (by simp [h])
  have z := spec x d h hd
  have r := close_run d t (divide x d) z.1 z.2.1
  refine .seq (.of_runs u ?_) (.seq v (.of_runs r ?_))
  · intro j
    have := Caps.init (x:=(digits x ++ digits d) ++ t) le_rfl j
    simp only [List.length_append,digits_len] at this
    omega
  · intro j
    have := frame_bound d t [] _ z.2.1 (by simp [z.1]) j
    unfold divide at this
    omega

#print axioms bounded
end FastLaw.TM.Div.Tight
