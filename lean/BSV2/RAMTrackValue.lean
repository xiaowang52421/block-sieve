import BSV2.RAMTrackScan
import BSV2.LunaEdgesTargets

/-! The union of all successful singleton stores is exactly the mathematical reachable set. -/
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

open SparseCount (codeDecode choices)
open scoped Classical

private theorem selected_mem {I : Type} {S : Finset I} {x : I} {p : Prop} [Decidable p] :
    x ∈ (if p then S else ∅) ↔ p ∧ x ∈ S := by
  split <;> simp_all

theorem reached_targets (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) :
    reached z P β S = Row.edgeTargets (code z) P β S := by
  ext y
  simp only [reached,selectArrivals,arrivals,hit,selected_mem,mem_biUnion,mem_univ,
    true_and,Row.edgeTargets,mem_filter,mem_image,visits,moved]
  exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun _ =>
    selected_mem.trans (and_congr_right fun _ => mem_singleton.trans eq_comm)

theorem reached_eq (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) :
    reached z P β S = Row.advance P β S :=
  (reached_targets z P β S).trans (Row.edgeTargets_eq (code z) P S)

end WideJob
end

end BSV2.RAM.Main.Job
