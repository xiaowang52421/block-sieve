import BSV2.LunaMovesFeedRows
import BSV2.RAMBuffersBasic
import BSV2.RAMEmitReach
import BSV2.LunaSpaceStart

/-! Store the entered input in slot zero of the physical buffers. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d b : ℕ} [Fact p.Prime]

noncomputable section

def seedBuffer (z : WideJob p d b) (D : Plate z) : Buffers z := putAt (emptyAt z) 0 D

variable [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {j : X → ℕ} {A : ∀ x, (u x).val.StripeRow} {rev : Bool} {i : ℕ}
  {F : Provider (p^(d+1))}

theorem luna_enter_buffer (L : SparseLayer Γ u F j)
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hm : ∀ y, (u y).val.Mask rev (j y) (BSV2.RAM.Recovery.block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => ((u y).val.cold 4+(u y).val.layerSize) +
        (points (u y) + rowFee F (u y) rev (j y))) (fun y w =>
      Installed (u y) rev (j y) (Γ.mem y) w ∧
      Stores (u y) rev (j y) (seedBuffer (u y) (input (u y) rev (j y) (A y))) w) := by
  refine (luna_enter_rows L t hi hj he hm hd).post ?_
  intro y w hw
  refine ⟨hw.1,hw.2.1,?_⟩
  intro k hk D hD
  by_cases e : k=0
  · subst k
    simp only [seedBuffer,putAt,↓reduceIte,Option.some.injEq] at hD
    subst D
    exact hw.2.2
  · simp only [seedBuffer,putAt,e,↓reduceIte,emptyAt,reduceCtorEq] at hD

omit [Fact (1<p^(d+1))] in
theorem luna_mask_frontier_input (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    maskPlate false (frontier z false j 0) (input z false j A) = input z false j A := by
  rw [frontier_zero]
  exact maskPlate_input z j A

end
end BSV2.RAM.Main.Job.WideJob

