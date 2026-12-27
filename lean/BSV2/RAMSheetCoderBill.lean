import BSV2.RAMSheetProducts
import BSV2.RAMSheetReserve
import BSV2.RAMVanderCommon

/-! Place the exact forward and adjoint coding costs in the same scan budget as the sampled transform. -/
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
open Appendix.Product.Machine (Vectors)
open Gen.Curve (rootAt)

theorem AtScale.coder_cost (e : AtScale z v β i) (F : Provider (p^(d+1))) :
    e.toBands.fee (volume z v) ≤ Hankel.slope (p^(d+1))*scanBill F z v ∧
    e.fromBands.fee (volume z v) ≤ Hankel.slope (p^(d+1))*scanBill F z v := by
  obtain ⟨hu,hs⟩ := sample_size z v
  have h := Hankel.both_fees (Curve.basis p d (samples z v)) (rootAt p d _)
    (ell_pos _) (Curve.rank_pos ..) hu hs e.count (volume z v)
  have hh := Nat.mul_le_mul_left (Hankel.slope (p^(d+1))) (power_bill F z v)
  exact ⟨h.1.trans hh,h.2.trans hh⟩

omit [Fact (1<p^(d+1))] in
theorem order_pos (z : WideJob p d b) : 0 < rankAt z :=
  z.val.rank_pos.trans_eq (rank_shift z)

omit [Fact (1<p^(d+1))] in
theorem volume_pos (z : WideJob p d b) (v : Request) (hg : 0<v.groups) : 0<volume z v := by
  have hn : 0<points z := by rw [number]; exact (Nat.pow_pos (by decide : 0<2)).trans_le z.property
  exact Nat.mul_pos hg (Nat.mul_pos hn (order_pos z))

end WideJob
end

end BSV2.RAM.Main.Job
