import BSV2.LunaReachMeter
import BSV2.LunaScaleDenseBranch
import BSV2.LunaSpaceLayerTimeBasic

/-! The uniform sparse branch contract for one stored layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section

def SparseExecution (p d b : ℕ) [Fact p.Prime] (F : Provider (p^(d+1))) : Prop :=
  ∀ ⦃X : Type⦄ ⦃Γ : Frame X⦄ ⦃u : X → WideJob p d b⦄ ⦃c : ℕ⦄ ⦃j : X → ℕ⦄
    ⦃i : ℕ⦄ ⦃rev : Bool⦄ ⦃A : ∀ y, (u y).val.StripeRow⦄,
    Meter Γ u F c j → i < 13 → Frozen Γ j → (∀ y, j y < H (u y).val.n+3) →
    (∀ y, (u y).val.Mask rev (j y) (BSV2.RAM.Recovery.block (u y).val.n 13) (Γ.mem y)) →
    (∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) →
    Work Γ (fun y => lapFee F (u y) (j y)) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y)))

end
end BSV2.RAM.Main.Job.WideJob

