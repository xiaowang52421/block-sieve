import BSV2.RAMPlateEffect
import BSV2.RAMPadRows

/-! The padded tray occupies a physical extension of the original rows, so taking its prefix projects exactly to the original groups. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

omit [Fact (1<p^(d+1))]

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

theorem hold {D : Plate z} (H : Groups (code z) m a D)
    (hr : Above j m w) (he : a+extent z≤j) : Groups (code z) w a D :=
  H.retain fun _ _ hi => hr.read (hi.trans_le he)

theorem plate_size (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => extent (u y)) :=
  (shape.lines.scope t).mul ((point_count (u:=u) t).mul (order_fast (u:=u) t))

end WideJob
end

end BSV2.RAM.Main.Job
