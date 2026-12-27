import BSV2.AppendixGridScan

/-! All three counters for one paired stage. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {p : Counter} {x : Address I}

structure Counts (D : Layout I) (m : Mem) (d : ℕ) : Prop where
  sites : Counter.Scanned D m d .sites
  tags : Counter.Scanned D m (d+(total I+1)) .tags
  volume : Counter.Scanned D m (d+2*(total I+1)) .volume

theorem Counts.transfer (hc : Counts D m d)
    (hw : ∀ i < d+3*(total I+1), w i=m i) : Counts D w d := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [hw _ (by omega),hc.sites i hi]
  · rw [hw _ (by omega),hc.tags i hi]
  · rw [hw _ (by omega),hc.volume i hi]

theorem Counts.ends (hc : Counts D m d) :
    m (d+total I) = D.V ∧ m (d+(total I+1)+total I) = D.M :=
  ⟨(hc.sites _ (Nat.lt_succ_self _)).trans D.totals.1,
    (hc.tags _ (Nat.lt_succ_self _)).trans D.totals.2.1⟩

def countCode := Cmd.seq (Counter.atScan .sites 0)
  (.seq (Counter.atScan .tags 1) (Counter.atScan .volume 2))

def countTime (N : ℕ) := 3*(18+Counter.scanTime N)

theorem counts_ok (s : Mem) (hm : Mask D m v d) (hr : Raw D m a)
    (ha : a+3*total I ≤ d) (hd : d+3*(total I+1) ≤ B) :
    ∃ w, Cmd.Runs m (Counter.allRegs s a v d (total I)) B (countTime (total I)) w countCode ∧
      Keeps d (3*(total I+1)) m w ∧ Counts D w d := by
  obtain ⟨m₁,h₁,hk₁,hv₁⟩ := Counter.atScan_ok (B:=B) .sites s hm hr ha (i:=0)
    (by omega) (by omega)
  simp only [zero_mul,add_zero] at hk₁ hv₁
  have hm₁ := hm.transfer (w:=m₁) (fun j hj => hk₁ j (Or.inl hj))
  have hr₁ := hr.transfer (w:=m₁) (fun j hj => hk₁ j (Or.inl (hj.trans_le ha)))
  obtain ⟨m₂,h₂,hk₂,hv₂⟩ := Counter.atScan_ok (B:=B) .tags s hm₁ hr₁ ha (i:=1)
    (by omega) (by omega)
  simp only [one_mul] at hk₂ hv₂
  have hm₂ := hm₁.transfer (w:=m₂) (fun j hj => hk₂ j (Or.inl (by omega)))
  have hr₂ := hr₁.transfer (w:=m₂) (fun j hj => hk₂ j (Or.inl (by omega)))
  obtain ⟨w,h₃,hk₃,hv₃⟩ := Counter.atScan_ok (B:=B) .volume s hm₂ hr₂ ha (i:=2)
    (by omega) (by omega)
  refine ⟨w,(Cmd.seq_ok h₁ (Cmd.seq_ok h₂ h₃)).mono (by unfold countTime;omega),
    fun i hi => ?_,⟨?_,?_,hv₃⟩⟩
  · rw [hk₃ _ (by omega),hk₂ _ (by omega),hk₁ _ (by omega)]
  · intro i hi
    rw [hk₃ _ (by omega),hk₂ _ (by omega),hv₁ i hi]
  · intro i hi
    rw [hk₃ _ (by omega),hv₂ i hi]

end BSV2.Appendix.Gen.Emit.Grid
