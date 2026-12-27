import BSV2.RAMSheetPair

/-! Coefficient matrix of the sampled code over the base ring, with a transposed decoding map. -/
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
omit [Fact (1<p^(d+1))]

def symbol (z : WideJob p d b) (v : Request) (r : Fin (columns z v)) (k : ℕ) :=
  (Curve.basis p d (samples z v)).encode ((Curve.point p d _ r.divNat)^k) r.modNat

def pullCode (β : ℕ) (Y : Expanded z v) : Blocks z v (blockCount z v β) :=
  fun t g x l => ∑ r, symbol z v r t.val * ravel Y r g x l

theorem packets_lane (D : Blocks z v (blockCount z v β)) (r : Fin (columns z v))
    (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    ravel (packets D) r g x l = ∑ t, symbol z v r t.val * D t g x l := by
  unfold ravel packets merge
  rw [digit_prod,Equiv.symm_apply_apply]
  unfold coded Coding.sampleCode PowerVec.pack Coding.eval
  erw [PowerVec.encode_sum]
  refine sum_congr rfl fun t _ => ?_
  erw [Function.comp_apply,PowerVec.encode_scale,mul_comm]
  rfl

theorem pull_pair (Y : Expanded z v) (D : Blocks z v (blockCount z v β))
    (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (pullCode β Y) D g l = blockPair (ravel Y) (ravel (packets D)) g l := by
  rw [pair_sites,pair_sites]
  refine sum_congr rfl fun x _ => ?_
  simp only [pullCode,packets_lane,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun t _ => by ring

end WideJob
end

end BSV2.RAM.Main.Job
