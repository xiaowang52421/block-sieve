import BSV2.LunaEdgesAt
import BSV2.RAMEmitWrite
import BSV2.RAMBuffersStage
import BSV2.LunaReachTransition
import BSV2.LunaReachResidentBitmap

/-! Write the normal part of the current section into a separate buffer slot. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {j i : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)} {a k : ℕ}

theorem Stage.writeNormal (W : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hi : Frozen Γ i) (he : ∀ y, i y < (sectionProgram (u y)).length)
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (normalAt (u y) rev (j y) (i y) (he y) (D y)))
      (fun y => extent (u y) + allowanceAt F (u y) rev (j y) (i y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have W' := W.scope t
  have E := W'.edge ha hk ne (fun y => hd (f y)) H
  have B := ResidentRows.bitmap (fun y => (H y).1) W'.layer.live (hi.scope t)
    (fun y => (he (f y)).le.trans_eq (sectionProgram_length _)) hk
  exact W'.layer.writeNormal (rev:=rev) rev (hi.scope t) (fun y => he (f y)) E B

end
end BSV2.RAM.Main.Job.WideJob
