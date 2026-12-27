import BSV2.RAMEmitMono
import BSV2.RAMEmitShear

/-! The coefficient and point calculations are uniform over every extension and yield both executable enumerators. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

open SparseCount (choices codeDecode)
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {Ξ : Scope X} [Fact (1<p^(d+1))]

theorem Phase.mono (L : Phase Γ u r s)
    (hs : ∀ i, P i = Tensor.Mono.plan
      (fun j => (((engine p d b).ticks (u i) j (r i))).asMono))
    (hm : ∀ i, M i = (ambient (u i)).expandMatrix (Tensor.product (Tensor.Mono.axes
      (fun j => (((engine p d b).ticks (u i) j (r i))).asMono)))) :
    Enumeration Γ u P M s := by
  apply L.enumerate
  intro Y Ξ f a w Q
  exact Q.mono (fun i => hs (f i)) (fun i => hm (f i))

theorem Phase.shear (L : Phase Γ u r s)
    (hs : ∀ i, P i = Tensor.pairPlan (Grid.Clock.pairs ((engine p d b).reference (u i) (r i))))
    (hm : ∀ i, M i = (Tensor.shearStep (Grid.Clock.pairs ((engine p d b).reference (u i) (r i)))
      (ambient (u i))).act) :
    Enumeration Γ u P M s := by
  apply L.enumerate
  intro Y Ξ f a w Q
  exact Q.shear (fun i => hs (f i)) (fun i => hm (f i))

end WideJob
end

end BSV2.RAM.Main.Job
