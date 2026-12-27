import BSV2.LunaSectionGridSheetBlocks

/-! Recovery of the transform on assigned rows, with zero off the sheet. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

namespace AtScale

theorem on_target (e : AtScale z v β i) (Y : Expanded z v) (t : OutputAt z v β)
    (g : Fin v.groups) (l : Fin z.val.lanes) (x : ↥(targets z v β i)) :
    e.receive Y t g x.val l = decoded e.pos e.width Y g l x t := by
  have hx : x.val.1 ∈ rowsAt z v β i := Coding.strip_mem.mp x.property
  rw [receive_at,ite_eq_left hx,← Equiv.sum_comp finProdFinEquiv]
  refine Eq.trans ?_ (Slots.as_recovery (Curve.basis p d (samples z v)) (Curve.rank_pos p d _)
    (Curve.point p d _) (targets z v β i) (firstSlots e.pos e.width)
    (extract (separate Y) g l) x t)
  refine sum_congr rfl ?_
  rintro ⟨j,c⟩ _
  rw [← digit_prod,e.weight_eq _ hx]
  simp only [ravel,(digit_split ..).1,(digit_split ..).2]
  rw [digit_prod]
  rfl

theorem reconstructed (e : AtScale z v β i) (hf : v.adj=false)
    (D : Blocks z v (blockCount z v β)) (t : OutputAt z v β)
    (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    e.receive (answers z (v.expand (aux z v)) (packets D)) t g x l =
      if x.1 ∈ rowsAt z v β i then (action z v).mulVec (Slice.lane (D t) g l) x else 0 := by
  split
  next hx =>
    let o : ↥(targets z v β i) := ⟨x,Coding.strip_mem.mpr hx⟩
    exact (e.on_target _ t g l o).trans (chosen_correct _ _ hf D g l o t)
  next hx => rw [receive_at,ite_eq_right hx]

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob