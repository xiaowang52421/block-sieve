import BSV2.RAMLongMath

/-! Factor the physical row buffer into equal slices, one per layer.
The split uses the same address order as the deposit pass. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open RowMem

def layerSize (x : Job p d b) := chunks x.P.r x.lanes*x.P.N*x.U
def layerBase (x : Job p d b) (u j : ℕ) := block x.n u + j*x.layerSize
def localWord (x : Job p d b) (i : x.Digits) : Fin x.layerSize :=
  digit (digit i.1 i.2.1) i.2.2
def LayerStored (x : Job p d b) (m : Mem) (u j : ℕ) (A : x.StripeRow) :=
  ∀ i : x.Digits, Rep (A i) (m (x.layerBase u j+(x.localWord i).val))

theorem span_eq (x : Job p d b) : x.span=(H x.n+3)*x.layerSize := by
  unfold span RowMem.count layerSize U
  simp only [Nat.mul_assoc]

theorem layer_end (x : Job p d b) (u : ℕ) (j : x.LayerIx) :
    x.layerBase u j.val + x.layerSize ≤ block x.n u+x.span := by
  rw [x.span_eq]
  exact Appendix.Product.Machine.Freq.row_end _ _ j.isLt

theorem layer_address (x : Job p d b) (u : ℕ) (j : x.LayerIx) (i : x.Digits) :
    block x.n u+(RowMem.word (P:=x.P) (L:=x.lanes) j i).val =
      x.layerBase u j.val+(x.localWord i).val := by
  change block x.n u+(((j.val*chunks x.P.r x.lanes+i.1.val)*x.P.N+i.2.1.val)*x.U+i.2.2.val)
      = block x.n u+j.val*(chunks x.P.r x.lanes*x.P.N*x.U)+
        ((i.1.val*x.P.N+i.2.1.val)*x.U+i.2.2.val)
  ring

theorem all_layers (x : Job p d b) (m : Mem) (u : ℕ) (A : x.Rows) :
    RowMem.Stored m (block x.n u) A ↔
      ∀ j : x.LayerIx, x.LayerStored m u j.val (x.slice A j) := by
  constructor
  · intro h j i
    rw [← x.layer_address u j i]
    exact h j i
  intro h j i
  have hh := h j i
  have e : Rep (x.slice A j i) (m (x.layerBase u j.val+(x.localWord i).val)) := hh
  rw [← x.layer_address u j i] at e
  exact e

theorem layer_size : Frozen (frame p d b) layerSize :=
  (shape.lines.mul shape.cols).mul shape.rank

theorem layer_base (t : Live (frame p d b) Γ f) (u : ℕ) {j : X → ℕ}
    (hj : Frozen Γ j) : Frozen Γ (fun z => (f z).layerBase u (j z)) :=
  ((gapAt u).scope t).add (hj.mul (layer_size.scope t))

end

end BSV2.RAM.Main.Job
