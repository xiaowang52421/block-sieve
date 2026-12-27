import BSV2.LunaSectionGridSheetPair

/-! Coefficients of the sampled code and its transposed decoder. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β : ℕ}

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

end
end BSV2.RAM.GridRun.Job.WideJob