import MachineTime

namespace FastLaw.TM
open WG.Tape WG.Input

/-- Both devices start on the unframed input itself. The initial framing
pass, needed by the stack program, is charged to both clocks. -/
def Guarded (p : Op) (hw : 1 < WG.Multi.width p) (z : Bits) (y : Bool) (T : ℕ) : Prop :=
  (∃ n ≤ T, WG.Multi.run (WG.Valid.guarded p hw) n (WG.Valid.first p z) = WG.Valid.last p y) ∧
  (∃ n ≤ T, (WG.Single.run (WG.Valid.guarded p hw) n (WG.Valid.loadRaw p z)).q = .done y)

theorem Guarded.mono {p : Op} {hw : 1 < WG.Multi.width p} {z : Bits} {y : Bool}
    {T U : ℕ} (h : Guarded p hw z y T) (le : T ≤ U) : Guarded p hw z y U := by
  obtain ⟨⟨n,hn,r⟩,⟨m,hm,q⟩⟩ := h
  exact ⟨⟨n,hn.trans le,r⟩,⟨m,hm.trans le,q⟩⟩

theorem guard_clocks {s n T : ℕ} (cost : n ≤ T) (len : s+1 ≤ T) :
    let M := WG.Valid.multiPrice (fun _ => n)
    M s ≤ 14*T ∧ WG.Valid.singlePrice M s ≤ 478*T^2 := by
  intro M
  have m : M s ≤ 14*T := by
    dsimp only [M,WG.Valid.multiPrice]
    omega
  refine ⟨m,?_⟩
  have pos : 1 ≤ T := by omega
  have sq : 1 ≤ T^2 := Nat.pow_pos pos
  unfold WG.Valid.singlePrice WG.Single.budget
  calc
    _ ≤ 14*T*(2*(T+14*T)+4*T)+T^2+T^2 := by
      apply Nat.add_le_add _ sq
      apply Nat.add_le_add _ sq
      exact Nat.mul_le_mul m (by omega)
    _ = _ := by ring

theorem guard_sim_tight {p : Op} {z : Bits} {y : Bool} {n T : ℕ}
    (r : Runs p (init (digits z)) (init [y]) n) (cost : n ≤ T) (len : z.length+1 ≤ T) :
    Guarded (.seq (.pop 1) p) (Nat.le_max_left 2 (WG.Multi.width p)) z y (478*T^2) := by
  obtain ⟨multi,single⟩ := WG.Valid.answered (T := fun _ => n) r
  obtain ⟨m,s⟩ := guard_clocks cost len
  have le : T ≤ T^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨⟨_,m.trans (by omega),multi⟩,⟨_,s,single⟩⟩

theorem guard_sim {p : Op} {z : Bits} {y : Bool} {n T : ℕ}
    (r : Runs p (init (digits z)) (init [y]) n) (cost : n ≤ T) (len : z.length+1 ≤ T) :
    Guarded (.seq (.pop 1) p) (Nat.le_max_left 2 (WG.Multi.width p)) z y (4096*T^2) :=
  (guard_sim_tight r cost len).mono (Nat.mul_le_mul_right _ (by decide))

#print Guarded
#check guard_sim
#print axioms Guarded.mono
#print axioms guard_clocks
#print axioms guard_sim_tight
#print axioms guard_sim
end FastLaw.TM
