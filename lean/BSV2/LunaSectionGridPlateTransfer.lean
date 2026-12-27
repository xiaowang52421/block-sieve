import BSV2.LunaSectionGridPlateEffect
import BSV2.RAMPadRows

/-! Padding and cropping preserve the original physical prefix. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β a j : ℕ} {m w : Mem}

theorem stretch_layout (D : Plate z) (v : Request) (β : ℕ) :
    asRows (stretch β v D) = padded (blockCount z v β * v.groups) (flattenRows (code z) D) := by
  funext i j
  unfold asRows stretch
  rw [digit_join]
  unfold padded
  split <;> rfl

theorem shrink_layout (h : FitsTray z v β) (D : BundleInput z v β)
    (r : Tray z v a D m) : Groups (code z) m a (shrink h D) := by
  refine flatten_iff.mp ?_
  intro i j k
  exact (tray_rows _).mp r (pindex h i) j k

theorem hold {D : Plate z} (h : Groups (code z) m a D)
    (hr : Above j m w) (he : a+extent z≤j) : Groups (code z) w a D :=
  h.retain fun _ _ hi => hr.read (hi.trans_le he)

theorem plate_size {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
    (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => extent (u y)) :=
  ((Job.shape b).lines.scope t).mul ((point_count (u:=u) t).mul (order_fast (u:=u) t))

end
end BSV2.RAM.GridRun.Job.WideJob