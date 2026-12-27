import BSV2.RAMWarmLoad

/-! Commit one transformed batch to exactly its own layer. The transpose
uses the output support bitmap and the forward branch passes through. -/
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

variable {rev : Bool} {i : ℕ}

theorem store_back (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hr : Frozen Γ r) (ha : Frozen Γ a) (hs : ∀ y, safe (u y) (r y) (a y))
    (ht : ∀ y, Directions (Γ.mem y) (r y) (chart (u y)))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (a y) (output (u y) rev (j y) (A y))) :
    Work Γ (fun y => (u y).val.layerSize) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow rev (j y) (A y))) := by
  have k y := below (u y) hi (he y)
  have q := Work.leave (e:=fun y => chart (u y))
    (D:=fun y => ((u y).val.resultRows rev (j y) (A y)).physical (access (u y)) (code (u y)))
    (S:=fun y => (u y).val.support rev (j y)) (!rev) ha (layer_ptr i t hj) hr
    ((gapAt 13).scope t) (shape.lines t) (shape.cols.scope t) (point_count (u:=u) t)
    (shape.rank.scope t) (width.scope t) (t.wide (bitSpace _)) ht
    (fun y => RAM.Rows.outbound (rank_shift (u y)) (hd y)) hm
    (fun y => .inr ((k y).trans ((Nat.le_add_right ..).trans (hs y).1)))
    (fun y => .inr ((k y).trans ((Nat.le_add_right ..).trans
      ((hs y).1.trans ((Nat.le_add_right ..).trans (hs y).2)))))
    (fun y => .inr (k y))
  refine (q.post ?_).mono fun y => (layer_bytes (u y).val).ge
  intro y w hw
  have hw' := hw.1.subset le_rfl (Nat.add_le_add_left (layer_bytes (u y).val).ge _)
  refine ⟨⟨Region.of_keeps hw' (Nat.le_add_right ..),Touch.output hw'⟩,layer_packed.mpr ?_⟩
  have eq := (RAM.Rows.back ((u y).val.resultRows rev (j y) (A y)) (access (u y))
    (code (u y)) (!rev) ((u y).val.support rev (j y))).trans
      (result_exact (u y).val rev (j y) (A y))
  exact (congrArg (PackedRows w ((u y).val.layerBase i (j y))) eq).mp hw.2

end WideJob
end

end BSV2.RAM.Main.Job
