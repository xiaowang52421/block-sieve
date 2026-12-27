import BSV2.LunaRateWorkspaceBackward
import BSV2.LunaRateWorkspaceDesign

/-! Forget layer certificates when calling the original workspace interface. -/
namespace BSV2.Sync
variable {E X : Type} [CommRing E] {d c : ℕ}

theorem PrimitiveLayer.toDepth {f : Endo E X} (h : PrimitiveLayer f) : Depth 1 f := by
  cases h with
  | move s w hw => exact Depth.move s w
  | shear m => exact Depth.shear m

theorem LayerDepth.toDepth {f : Endo E X} (h : LayerDepth d f) : Depth d f := by
  induction h with
  | zero => exact Depth.idle 0
  | step h => exact h.toDepth
  | seq hf hg ihf ihg => exact ihf.seq ihg

theorem LayerSpace.toSpace {f : Endo E X} (h : LayerSpace d c f) : Space d c f :=
  fun W _ hw j => (h W hw j).toDepth

end BSV2.Sync
