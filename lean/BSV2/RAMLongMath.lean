import BSV2.RAMMainStages

/-! The exact linear map of each long-transform layer. Mask columns
before a forward transform, mask rows after the transpose. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section

abbrev LayerIx (x : Job p d b) := Wave.Level x.n
abbrev Digits (x : Job p d b) := Wave.WordIx x.P x.lanes
abbrev PlaneRow (x : Job p d b) := Plane x.P.N x.U → ZMod (p^(d+1))
abbrev StripeRow (x : Job p d b) := x.Digits → V (p^(d+1)) x.lanes

def labels (x : Job p d b) (rev : Bool) := if rev then x.wanted else x.given
def support (x : Job p d b) (rev : Bool) (j : ℕ) := (x.labels rev).entries x.P j
def transform (x : Job p d b) (rev : Bool) (j : ℕ) (A : x.PlaneRow) : x.PlaneRow :=
  if rev then
    Row.pick (x.support rev j ×ˢ univ)
      ((x.basis.expandMatrix x.design.data.F.forwardMatrix).transpose.mulVec A)
  else
    maskedTransform x.basis x.design.data.F.forwardMatrix (x.support rev j) A

def slice (x : Job p d b) (A : x.Rows) (j : x.LayerIx) : x.StripeRow :=
  fun i s => A (j,s,i)

def applyRow (x : Job p d b) (rev : Bool) (j : ℕ) (A : x.StripeRow) : x.StripeRow :=
  fun i s => x.transform rev j (fun t => A (i.1,t) s) i.2

def pass (x : Job p d b) (rev : Bool) (A : x.Rows) : x.Rows :=
  fun z => x.applyRow rev z.1.val (x.slice A z.1) z.2.2 z.2.1

theorem forward_spec (x : Job p d b) (F : ℕ → ZMod b) :
    x.primal (x.massVector F) (x.pass false (x.scattered F)) := by
  funext ⟨k,w,a⟩
  exact run_layer x.design.data x.given (lanes_pos (p^(d+1)) (H x.n))
    (onSmall x.n (x.massVector F)) w k a

theorem transform_pair (x : Job p d b) (j : ℕ) (A B : x.PlaneRow) :
    pairing (maskedTransform x.basis x.design.data.F.forwardMatrix
      (x.support true j) A) B = pairing A (x.transform true j B) := by
  let M := x.basis.expandMatrix x.design.data.F.forwardMatrix
  let S := x.support true j ×ˢ (univ : Finset (Fin x.U))
  have h := Row.transpose_pair M.transpose (Row.pick S A) B
  rw [Matrix.transpose_transpose] at h
  exact h.trans (Row.pick_pair S A (M.transpose.mulVec B))

end

end BSV2.RAM.Main.Job
