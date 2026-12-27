import BSV2.RAMEmitMaps
import BSV2.LunaSectionMono

/-! Instantiate the two uniform enumerators with the exact even and odd pieces of the synchronized program. -/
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

def evenStep (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :=
  sectionStep z (2*r) (by rw [sectionProgram_length];omega)

def oddStep (z : WideJob p d b) (r : ℕ) (hr : r < clockAt z) :=
  sectionStep z (2*r+1) (by rw [sectionProgram_length];omega)

theorem Phase.even (L : Phase Γ u r s) :
    Enumeration Γ u (fun i => (evenStep (u i) (r i) (L.tick i)).plan)
      (fun i => (evenStep (u i) (r i) (L.tick i)).act) s :=
  L.mono (fun i => sectionStep_mono_plan _ _ (L.tick i))
    (fun i => sectionStep_mono_act _ _ (L.tick i))

theorem Phase.odd (L : Phase Γ u r s) :
    Enumeration Γ u (fun i => (oddStep (u i) (r i) (L.tick i)).plan)
      (fun i => (oddStep (u i) (r i) (L.tick i)).act) s :=
  L.shear (fun i => lunaSectionShear_plan _ _ (L.tick i))
    (fun i => lunaSectionShear_act _ _ (L.tick i))

end WideJob
end

end BSV2.RAM.Main.Job
