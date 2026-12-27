import BSV2.RAMWarmStripe
import BSV2.RAMBatchConjugate

/-! Factor each long-layer specification into its input projection, an ordinary
expanded matrix product, and its output projection. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section

def sourceRows (x : Job p d b) (rev : Bool) (j : ℕ) (A : x.StripeRow) :=
  (x.rolled A).clamp rev (x.support rev j)

def resultRows (x : Job p d b) (rev : Bool) (j : ℕ) (A : x.StripeRow) :=
  (x.sourceRows rev j A).act rev (x.basis.expandMatrix x.design.data.F.forwardMatrix)

theorem source_forward (x : Job p d b) (j : ℕ) (A : x.StripeRow)
    (i : Fin x.packs) (l : Fin x.lanes) :
    (fun t => x.sourceRows false j A i t l) =
      Row.pick (x.support false j ×ˢ univ) (fun t => A (i,t) l) := by
  funext t
  unfold Row.pick
  split
  · next h =>
    have ht := (Finset.mem_product.mp h).1
    simp [sourceRows,RAM.Rows.clamp,rolled,allows,ht]
  next h =>
    have ht : t.1 ∉ x.support false j := fun q => h (Finset.mem_product.mpr ⟨q,mem_univ _⟩)
    simp [sourceRows,RAM.Rows.clamp,allows,ht]

theorem source_reverse (x : Job p d b) (j : ℕ) (A : x.StripeRow) :
    x.sourceRows true j A=x.rolled A := by
  funext i t
  simp [sourceRows,RAM.Rows.clamp,allows]

theorem result_exact (x : Job p d b) (rev : Bool) (j : ℕ) (A : x.StripeRow) :
    (x.resultRows rev j A).clamp (!rev) (x.support rev j) =
      x.rolled (x.applyRow rev j A) := by
  funext i t l
  cases rev
  · simp [RAM.Rows.clamp,allows,resultRows,RAM.Rows.act,source_forward]
    rfl
  by_cases h : t.1 ∈ x.support true j <;>
    simp [resultRows,RAM.Rows.clamp,allows,source_reverse,RAM.Rows.act,
      rolled,applyRow,transform,Row.pick,Finset.mem_product,h]
  rfl

end

end BSV2.RAM.Main.Job
