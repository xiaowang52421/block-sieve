import BSV2.LunaMovesFeedBuffer
import BSV2.RAMBuffersMeter
import BSV2.LunaSpaceFinish
import BSV2.LunaSpaceLayerTimeBasic
import BSV2.RAMWorkSeq

/-! Execute a stored layer with a supplied physical buffer transition. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {j : X → ℕ} {A : ∀ x, (u x).val.StripeRow} {rev : Bool} {i k c : ℕ}
  {F : Provider (p^(d+1))} {C : ∀ x, Buffers (u x)}

omit [Fact (1<p^(d+1))] in
private theorem luna_piece_le_lap (F : Provider (p^(d+1)))
    (z : WideJob p d b) (j : ℕ) : pieceFee F z j ≤ lapFee F z j := by
  unfold lapFee
  omega

namespace Meter

theorem execute (M : Meter Γ u F c j) (hi : i<13) (hj : Frozen Γ j)
    (he : ∀ y, j y<H (u y).val.n+3)
    (hm : ∀ y, (u y).val.Mask rev (j y) (BSV2.RAM.Recovery.block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y))
    (hk : k<8)
    (core : Transition Γ u rev j (fun y => seedBuffer (u y) (input (u y) rev (j y) (A y)))
      C (fun y => lapFee F (u y) (j y)))
    (endval : ∀ y, C y k = some (discharged (u y) rev (j y) (A y))) :
    Work Γ (fun y => lapFee F (u y) (j y)) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y))) := by
  have leFee y := luna_piece_le_lap F (u y) (j y)
  have enter : Work Γ (fun y => lapFee F (u y) (j y)) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧
      Stores (u y) rev (j y) (seedBuffer (u y) (input (u y) rev (j y) (A y))) w) :=
    (luna_enter_buffer M.layer M.layer.live hi hj he hm hd).mono
      (fun y => ((M.bill y).entry_le rev).trans (leFee y))
  have run : Work Γ (fun y => lapFee F (u y) (j y)) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧ Stores (u y) rev (j y) (C y) w) := by
    refine enter.chain ?_
    intro Y Δ f v hv
    refine (core v (fun y => (hv y).2)).post ?_
    intro y w hw
    exact ⟨(hv y).1.after hw.1,hw.2⟩
  refine run.chain ?_
  intro Y Δ f v hv
  have done := finish_buffer (M.layer.live.trans v) hi (hj.scope v) (fun y => he (f y))
    hk (fun y => (hv y).1) (fun y => (hv y).2) (fun y => endval (f y))
  exact done.mono (fun y => ((M.bill (f y)).return_le).trans (leFee (f y)))

end Meter
end
end BSV2.RAM.Main.Job.WideJob

