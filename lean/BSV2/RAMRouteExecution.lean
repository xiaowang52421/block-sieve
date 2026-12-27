import BSV2.RAMRouteResults
import BSV2.LunaReachBranchDef

/-! Both orientations start from memory containing only a masked row. The only extra input to the execution lemma is the verified common budget and capacity, packaged in the meter. -/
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

theorem sparseExecution (p d b : ℕ) [Fact p.Prime] (F : Provider (p^(d+1))) :
    SparseExecution p d b F := by
  let : Fact (1<p^(d+1)) := ⟨Job.two p d⟩
  intro X Γ u c j i rev A M hi hj he hm hd
  cases rev
  · exact M.execute hi hj he hm hd (by decide : 1<8) (M.forward A) (fun _ => rfl)
  · exact M.execute hi hj he hm hd (by decide : 2<8) (M.reverse A) (fun _ => rfl)

end WideJob
end

end BSV2.RAM.Main.Job
