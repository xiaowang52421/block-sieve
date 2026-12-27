import BSV2.RAMLongMasked
import BSV2.RAMBatchMemory

/-! Relate a live layer and the grouped representation without moving any word. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

abbrev packs (x : Job p d b) := chunks x.P.r x.lanes

abbrev Strip (x : Job p d b) (N : ℕ) :=
  RAM.Rows (p^(d+1)) x.lanes x.packs N x.U

def rolled (x : Job p d b) (A : x.StripeRow) : x.Strip x.P.N :=
  fun i j => A (i,j)

theorem layer_bytes (x : Job p d b) : x.layerSize = x.packs*(x.P.N*x.U) :=
  Nat.mul_assoc ..

theorem layer_packed {m : Mem} {u j : ℕ} {A : x.StripeRow} :
    x.LayerStored m u j A ↔ PackedRows m (x.layerBase u j) (x.rolled A) := by
  have e (i : x.Digits) : x.layerBase u j + (x.localWord i).val =
      x.layerBase u j + i.1.val*(x.P.N*x.U) + i.2.1.val*x.U + i.2.2.val := by
    change x.layerBase u j+((i.1.val*x.P.N+i.2.1.val)*x.U+i.2.2.val) = _
    rw [Nat.add_mul,Nat.mul_assoc]
    simp only [Nat.add_assoc]
  refine ⟨fun h i l r => ?_,fun h i => ?_⟩
  · have q := h (i,l,r)
    rw [e] at q
    exact q
  rw [e]
  exact h i.1 i.2.1 i.2.2

theorem layer_ptr {j : X → ℕ} (i : ℕ) (t : Live (frame p d b) Γ f)
    (hj : Frozen Γ j) : Frozen Γ (fun z => (f z).layerBase i (j z)) :=
  ((gapAt i).scope t).add (hj.mul (((shape.lines.mul shape.cols).mul shape.rank).scope t))

end

end BSV2.RAM.Main.Job
