import BSV2.RAMPlateLayout

/-! Cropping the scale output to the original groups yields the corresponding operator on every physical lane. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

def fragment (z : WideJob p d b) (v : Request) (adj : Bool)
    (g : Site z → ZMod (p^(d+1))) (T : Finset (Site z)) :=
  if adj then (action z v).transpose.mulVec (Row.pick T g)
  else Row.pick T ((action z v).mulVec g)

def portion (z : WideJob p d b) (v : Request) (adj : Bool)
    (T : Finset (Site z)) (D : Plate z) : Plate z :=
  fun g x l => fragment z v adj (fun y => D g y l) T x

theorem AtScale.contract (e : AtScale z v β i) (h : FitsTray z v β)
    (adj : Bool) (D : Plate z) :
    shrink h (e.routed adj (stretch β v D)) = portion z v adj (targets z v β i) D := by
  funext g x l
  have a := congrFun (shrink_stretch h D) g
  have eq : Slice.lane (stretch β v D (pindex h g).divNat) (pindex h g).modNat l =
      fun y => D g y l := funext fun y => congrFun (congrFun a y) l
  have h₁ := e.routed_lane adj (stretch β v D) (pindex h g).divNat (pindex h g).modNat l
  rw [eq] at h₁
  exact congrFun h₁ x

end WideJob
end

end BSV2.RAM.Main.Job
