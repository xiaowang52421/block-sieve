import BSV2.AppendixGridColumns

/-! The three physical columns are written without changing any
other words. This is the only table-building pass with a factor G. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}

structure Raw (D : Layout I) (m : Mem) (a : ℕ) : Prop where
  root : Column D m a .root
  width : Column D m (a+total I) .width
  rank : Column D m (a+2*total I) .rank

theorem Raw.transfer (hr : Raw D m a) (hk : ∀ i < a+3*total I, w i=m i) :
    Raw D w a :=
  ⟨hr.root.transfer (fun i hi => hk i (by omega)),
    hr.width.transfer (fun i hi => hk i (by omega)),
    hr.rank.transfer (fun i hi => hk i (by omega))⟩

def rawCode := Cmd.seq (atColumn .root 0)
  (.seq (atColumn .width 1) (atColumn .rank 2))

def rawTime (N G : ℕ) := 3*(14+columnTime N G)

theorem raw_ok (s : Mem) (hx : Axes D m h g c) (hc : c ≤ a)
    (ha : a+3*total I ≤ B) (hb : 2 ≤ B) :
    ∃ w, Cmd.Runs m (columnRegs s a (total I) h g G) B (rawTime (total I) G) w rawCode ∧
      Keeps a (3*total I) m w ∧ Raw D w a := by
  obtain ⟨m₁,h₁,hk₁,hv₁⟩ := atColumn_ok (B:=B) .root s hx hc (j:=0) (by omega) (by omega)
  simp only [zero_mul,add_zero] at hk₁ hv₁
  have hx₁ := hx.transfer (w:=m₁) (fun j hj => hk₁ j (Or.inl (hj.trans_le hc)))
  obtain ⟨m₂,h₂,hk₂,hv₂⟩ := atColumn_ok (B:=B) .width s hx₁ hc (j:=1) (by omega) (by omega)
  simp only [one_mul] at hk₂ hv₂
  have hx₂ := hx₁.transfer (w:=m₂) (fun j hj => hk₂ j (Or.inl (by omega)))
  obtain ⟨w,h₃,hk₃,hv₃⟩ := atColumn_ok (B:=B) .rank s hx₂ hc (j:=2) (by omega) hb
  refine ⟨w,(Cmd.seq_ok h₁ (Cmd.seq_ok h₂ h₃)).mono (by unfold rawTime;omega),
    fun i hi => ?_,⟨hv₁.transfer ?_,hv₂.transfer ?_,hv₃⟩⟩
  · rw [hk₃ _ (by omega),hk₂ _ (by omega),hk₁ _ (by omega)]
  · intro i hi
    rw [hk₃ _ (by omega),hk₂ _ (by omega)]
  · intro i hi
    exact hk₃ _ (Or.inl (by omega))

end BSV2.Appendix.Gen.Emit.Grid
