import BSV2.LunaSelectNetCount
import BSV2.LunaSpaceNetDispatch
import BSV2.ListedShearTensor

/-! Replicate the actual dispatched circuit on each coordinate. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Bank Coding BSV2.Appendix.Gen
noncomputable section
variable {b v K e G t o : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

def parallelNet (b v K e : ℕ) (C : Radix.Letters I) (m : Mem) (t o : ℕ) :
    Net (ZMod b) (Cell I e) (Cell I e) :=
  let p := dispatchNet b v K (total I) (total I) m t o
  let q (j : Fin e) : Net (ZMod b) (Cell I e) (Address I) := (p.pre (fun i => some (((Radix.code C).symm i),j))).post (Radix.code C)
  (Net.collectFin (A:=fun _ => Address I) q).post (fun i : Cell I e => (⟨i.2,i.1⟩ : Σ _ : Fin e, Address I))

omit [∀ i, DecidableEq (I i)] in
theorem parallelNet_run (C : Radix.Letters I) (m : Mem) :
    (parallelNet b v K e C m t o).run = parallelPages b v K e C m t o := by
  funext x i
  unfold parallelNet parallelPages applyPage
  dsimp only
  rw [Net.run_post]
  change (Net.collectFin (A:=fun _ : Fin e => Address I) _).run x
    (⟨i.2,i.1⟩ : Σ _ : Fin e, Address I) = _
  rw [Net.run_collectFin,Net.run_post,Net.run_pre,dispatchNet_run]
  rfl

omit [∀ i, DecidableEq (I i)] in
theorem size_parallelNet (C : Radix.Letters I) (m : Mem) :
    (parallelNet b v K e C m t o).size = e*(dispatchNet b v K (total I) (total I) m t o).size := by
  unfold parallelNet
  rw [Net.size_post,Net.size_collectFin]
  simp only [Net.size_post,Net.size_pre,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  rfl

variable [NeZero b] {α : ℝ} (U : UniformShear b α) {m : Mem}

theorem size_parallelNet_full (C : Radix.Letters I) (Q : Pairs I)
    (h : Ledger (Layout.full C Q) m o) (hp : U.Pages t (denseK G (total I)) m) :
    (parallelNet b U.factor (denseK G (total I)) e C m t o).size =
      e * (Listed.globalTable Q (tagAt (Layout.full C Q)) U.table).count := by
  rw [size_parallelNet,size_dispatchNet]
  change e * (∑ j : Fin (m (o+2)), bankCount b U.factor (denseK G (total I)) (total I) m t o j) = _
  rw [full_ledger_bankCount U C Q h hp]

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView




