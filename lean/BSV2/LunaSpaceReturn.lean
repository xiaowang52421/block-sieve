import BSV2.LunaSpaceExit
import BSV2.RAMWarmReturn

/-! Commit a reverse result already projected onto the physical support. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ y, (u y).val.StripeRow} {i : ℕ}

private theorem clamp_all {b L k M U : ℕ} (D : RAM.Rows b L k M U) (S : Finset (Fin M)) :
    D.clamp true S = D := by
  funext g x
  simp [RAM.Rows.clamp,allows]

theorem store_back_reverse (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hr : Frozen Γ r) (ha : Frozen Γ a) (hs : ∀ y, safe (u y) (r y) (a y))
    (ht : ∀ y, Directions (Γ.mem y) (r y) (chart (u y)))
    (hm : ∀ y, (u y).val.Mask true (j y) (BSV2.RAM.Recovery.block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (a y)
      (maskPlate false (startSet (u y) true (j y)) (output (u y) true (j y) (A y)))) :
    Work Γ (fun y => (u y).val.layerSize) (fun y w =>
      (u y).val.Changed i (j y) (Γ.mem y) w ∧
      (u y).val.LayerStored w i (j y) ((u y).val.applyRow true (j y) (A y))) := by
  have k y := below (u y) hi (he y)
  have hd' y : PackedRows (Γ.mem y) (a y)
      (((u y).val.rolled ((u y).val.applyRow true (j y) (A y))).physical
        (access (u y)) (code (u y))) := by
    apply RAM.Rows.outbound (rank_shift (u y))
    exact (congrArg (Groups (code (u y)) (Γ.mem y) (a y))
      (maskPlate_output_reverse (u y) (j y) (A y))).mp (hd y)
  have q := Work.leave (e:=fun y => chart (u y))
    (D:=fun y => ((u y).val.rolled ((u y).val.applyRow true (j y) (A y))).physical
      (access (u y)) (code (u y)))
    (S:=fun y => (u y).val.support true (j y)) true ha (layer_ptr i t hj) hr
    ((gapAt 13).scope t) (shape.lines t) (shape.cols.scope t) (point_count (u:=u) t)
    (shape.rank.scope t) (width.scope t) (t.wide (bitSpace _)) ht hd' hm
    (fun y => .inr ((k y).trans ((Nat.le_add_right ..).trans (hs y).1)))
    (fun y => .inr ((k y).trans ((Nat.le_add_right ..).trans
      ((hs y).1.trans ((Nat.le_add_right ..).trans (hs y).2)))))
    (fun y => .inr (k y))
  refine (q.post ?_).mono fun y => (layer_bytes (u y).val).ge
  intro y w hw
  have hw' := hw.1.subset le_rfl (Nat.add_le_add_left (layer_bytes (u y).val).ge _)
  refine ⟨⟨Region.of_keeps hw' (Nat.le_add_right ..),Touch.output hw'⟩,layer_packed.mpr ?_⟩
  have eq := (RAM.Rows.back ((u y).val.rolled ((u y).val.applyRow true (j y) (A y)))
    (access (u y)) (code (u y)) true ((u y).val.support true (j y))).trans
      (clamp_all _ _)
  exact (congrArg (PackedRows w ((u y).val.layerBase i (j y))) eq).mp hw.2

end
end BSV2.RAM.Main.Job.WideJob

