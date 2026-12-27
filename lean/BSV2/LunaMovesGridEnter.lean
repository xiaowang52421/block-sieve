import BSV2.LunaMovesGridInstallFlags
import BSV2.LunaMovesGridBuildRows

/-! The complete entry sequence retains the input in slot zero. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {rev : Bool} {j : X → ℕ} {D : ∀ y, Plate (u y)}

theorem enter_buffer (L : SparseLayer Γ u F j)
    (hm : ∀ y, (u y).val.Mask rev (j y) 0 (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (slotAt (u y) 0) (D y)) :
    Work Γ (fun y => ((u y).val.cold 4 + points (u y)) + rowFee F (u y) rev (j y))
      (fun y w => Stores (u y) rev (j y) (seedBuffer (u y) (D y)) w) := by
  refine (install_flags L.live hm hd).seq (S:=fun y => rowFee F (u y) rev (j y)) ?_
  intro Y Δ f t H
  refine ((L.scope t).buildRows (flagsAt_frozen (L.live.trans t)) (fun y => (H y).2.1)).post ?_
  intro y w hw
  have pr := (H y).1.advance hw.1 (baseAt_le_slotAt (u (f y)) 8)
  have hr : ResidentRows (u (f y)) rev (j (f y)) w := by
    refine ⟨pr,?_⟩
    simpa only [sectionProgram_length] using hw.2
  apply seed_stores hr
  refine ((H y).2.2).retain ?_
  intro a h₁ h₂
  exact hw.1.read (h₂.trans_le (slotAt_before_flags (u (f y)) (by decide : 0 < 8)))

end
end BSV2.RAM.GridRun.Job.WideJob
