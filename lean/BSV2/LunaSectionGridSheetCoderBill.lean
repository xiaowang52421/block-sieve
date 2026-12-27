import BSV2.LunaSectionGridSheetReserve
import BSV2.LunaMovesGridProducts
import BSV2.RAMVanderCommon

/-! Coding and its transpose share the scan allowance. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Gen.Curve (rootAt)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

theorem AtScale.coder_cost (e : AtScale z v β i) (F : Kernel (p^(d+1))) :
    e.toBands.fee (volume z v) ≤ Hankel.slope (p^(d+1))*scanBill F z v ∧
    e.fromBands.fee (volume z v) ≤ Hankel.slope (p^(d+1))*scanBill F z v := by
  obtain ⟨hu,hs⟩ := sample_size z v
  have h := Hankel.both_fees (Curve.basis p d (samples z v)) (rootAt p d _)
    (ell_pos _) (Curve.rank_pos ..) hu hs e.count (volume z v)
  have hh := Nat.mul_le_mul_left (Hankel.slope (p^(d+1))) (power_bill F z v)
  exact ⟨h.1.trans hh,h.2.trans hh⟩

omit [Fact p.Prime] in
theorem order_pos (z : WideJob p d b) : 0 < rankAt z :=
  z.val.rank_pos.trans_eq (rank_shift z)

omit [Fact p.Prime] in
theorem volume_pos (z : WideJob p d b) (v : Request) (hg : 0<v.groups) : 0<volume z v := by
  have hn : 0<points z := z.property
  exact Nat.mul_pos hg (Nat.mul_pos hn (order_pos z))

end
end BSV2.RAM.GridRun.Job.WideJob