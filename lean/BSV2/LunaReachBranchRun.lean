import BSV2.LunaReachBranchDef
import BSV2.LunaRateReady

/-! Select the sparse execution or the dense layer and charge the corresponding layer bill. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {F : Provider (p^(d+1))}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {c : ℕ}
variable {j : X → ℕ} {i : ℕ} {rev : Bool} {A : ∀ y, (u y).val.StripeRow}

theorem SparseExecution.run (s : SparseExecution p d b F)
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (ready : ∀ y, ReadyBill F c (u y))
    (hi : i < 13) (hj : Frozen Γ j) (he : ∀ y, j y < H (u y).val.n+3)
    (hm : ∀ y, (u y).val.Mask rev (j y) (BSV2.RAM.Recovery.block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => layerBill F (u y) (j y)) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y))) := by
  classical
  unfold layerBill
  refine choose_dense (F:=F) (c:=max c 32+1)
    (R:=fun y => if sparseJ (u y) (j y) then lapFee F (u y) (j y) else fullCost F 4 (u y))
    t hi hj he (fun y => (ready y).cap) hm hd (fun y => (ready y).alpha) ?_ ?_
  · intro y hn
    simp only [hn,↓reduceIte,le_refl]
  intro Y Δ f v L hm' hd'
  let M : Meter Δ (fun y => u (f y)) F c (fun y => j (f y)) :=
    ⟨⟨L,fun y => (ready (f y)).temp,fun y => (ready (f y)).cap⟩,
      fun y => (ready (f y)).charge _ (L.sparse y)⟩
  refine (s M hi (hj.scope v) (fun y => he (f y)) hm' hd').mono ?_
  intro y
  simp only [L.sparse y,↓reduceIte,le_refl]

end
end BSV2.RAM.Main.Job.WideJob
