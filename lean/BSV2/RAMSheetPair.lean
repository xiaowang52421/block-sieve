import BSV2.RAMSheetReconstruction
import BSV2.RAMSamplePair

/-! Adjunction of the implemented sparse recovery and injection in the flattened layouts. -/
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

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
variable {g : Fin v.groups} {l : Fin z.val.lanes}

def blockPair (X Y : Blocks z v J) (g : Fin v.groups) (l : Fin z.val.lanes) :=
  ∑ t, BSV2.pairing (Slice.lane (X t) g l) (Slice.lane (Y t) g l)

omit [Fact (1<p^(d+1))] in
theorem pair_sites (X Y : Blocks z v J) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair X Y g l = ∑ x : Site z, ∑ t, X t g x l * Y t g x l :=
  sum_comm

theorem AtScale.send_pair (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (Y : Expanded z v) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (ravel (e.sendRows D)) (ravel Y) g l =
      blockPair D (e.receive Y) g l := by
  rw [pair_sites,pair_sites]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x.1 ∈ rowsAt z v β i
  · simp only [send_at,receive_at,hx,↓reduceIte,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun t _ => sum_congr rfl fun c _ => by ring
  simp only [send_at,receive_at,hx,↓reduceIte,zero_mul,mul_zero,sum_const_zero]

end WideJob
end

end BSV2.RAM.Main.Job
