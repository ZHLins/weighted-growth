import Cost

namespace FastLaw.TM
open WG.Tape WG.Input
variable {ι : Type} {b : ι → ℕ} {x y z : ι → Bits}

/-- Absorb a fixed linear tape scan into the common budget. -/
theorem Fits.linear (h : Fits b x) (c : ℕ) : Small b (fun i => c*((x i).length+1)) :=
  (Small.num b c).mul (Small.add h (Small.num b 1))

theorem Raw.keep (h : Raw b x y) (v : ι → Bits) :
    Raw b (fun i => x i ++ v i) (fun i => y i ++ v i) := by
  obtain ⟨p,t,a,r⟩ := h
  exact ⟨p,t,a,fun i => (r i).keep _⟩

theorem Raw.dipWord (h : Raw b x y) (v : Fits b z) :
    Raw b (fun i => digits (z i) ++ x i) (fun i => digits (z i) ++ y i) := by
  obtain ⟨p,t,a,r⟩ := h
  exact ⟨dip p,_,(a.add ((Small.num b 18).mul v)).add (Small.num b 12),
    fun i => (r i).dipWord _⟩

theorem Raw.drop (h : Fits b x) : Raw b (fun i => digits (x i)) (fun _ => []) :=
  ⟨dropWord,_,((Small.num b 4).mul h).add (Small.num b 3),fun i => drop_ok (x i)⟩

theorem F.both (h : F b x y) (k : F b x z) :
    Raw b (fun i => digits (x i)) (fun i => digits (y i) ++ digits (z i)) := by
  have copy : Raw b (fun i => digits (x i)) (fun i => digits (x i) ++ digits (x i)) :=
    ⟨clone,_,h.src.linear 100,fun i => clone_ok (x i)⟩
  exact copy.trans ((h.2.keep _).trans (k.2.dipWord h.dst))

theorem F.append (h : F b x y) (k : F b x z) : F b x (fun i => y i ++ z i) := by
  refine ⟨h.src,(h.both k).trans ⟨WG.Gen.joinP,_,h.dst.linear 18,fun i => ?_⟩⟩
  exact (WG.Gen.join_ok _ _).le (by omega)

theorem F.wrap (h : F b x y) : F b x (fun i => digits (y i)) := by
  refine ⟨h.src,h.2.trans ⟨WG.Gen.sealP,_,h.dst.linear 40,fun i => ?_⟩⟩
  exact (WG.Gen.seal_ok _).le (by rw [digits_len];omega)

theorem F.pair (h : F b x y) (k : F b x z) :
    F b x (fun i => digits (y i) ++ digits (z i)) :=
  h.wrap.append k.wrap

theorem F.peel (h : F b x (fun i => digits (y i) ++ z i)) :
    Fits b y ∧ Fits b z ∧
    Raw b (fun i => digits (x i)) (fun i => digits (y i) ++ digits (z i)) := by
  have left : Fits b y := Small.mono h.dst (fun i => by rw [List.length_append,digits_len];omega)
  have right : Fits b z := Small.mono h.dst (fun i => by rw [List.length_append];omega)
  refine ⟨left,right,h.2.trans ⟨WG.Gen.peel,_,left.linear 24,fun i => ?_⟩⟩
  exact (WG.Gen.peel_ok _ _).le (by omega)

theorem F.splitL (h : F b x (fun i => digits (y i) ++ z i)) : F b x y := by
  obtain ⟨left,right,r⟩ := h.peel
  have e := r.trans ((Raw.drop right).dipWord left)
  exact ⟨h.src,by simpa only [List.append_nil] using e⟩

theorem F.splitR (h : F b x (fun i => digits (y i) ++ z i)) : F b x z := by
  obtain ⟨left,_,r⟩ := h.peel
  exact ⟨h.src,r.trans ((Raw.drop left).keep (fun i => digits (z i)))⟩

theorem F.fst (h : F b x (fun i => digits (y i) ++ digits (z i))) : F b x y :=
  h.splitL

theorem F.snd (h : F b x (fun i => digits (y i) ++ digits (z i))) : F b x z := by
  have r : F b x (fun i => digits (z i) ++ []) :=
    h.splitR.congr (fun i => (List.append_nil _).symm)
  exact r.splitL

#print axioms Fits.linear
#print axioms Raw.keep
#print axioms Raw.dipWord
#print axioms Raw.drop
#print axioms F.both
#print axioms F.append
#print axioms F.wrap
#print axioms F.pair
#print axioms F.peel
#print axioms F.splitL
#print axioms F.splitR
#print axioms F.fst
#print axioms F.snd
end FastLaw.TM
