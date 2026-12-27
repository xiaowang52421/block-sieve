import BSV2.LunaReachGridRows
import BSV2.LunaScaleGridBitmap

/-! Any resident frontier can serve as the input bitmap for a separate plate slot. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {rev : Bool} {j i : X → ℕ} {k : ℕ}

theorem ResidentRows.bitmap (h : ∀ y, ResidentRows (u y) rev (j y) (Γ.mem y))
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (hi : Frozen Γ i)
    (bound : ∀ y, i y ≤ 2 * clockAt (u y)) (hk : k < 8) :
    Bitmap Γ u (fun y => flagRow (u y) (flagsAt (u y)) (i y))
      (fun y => slotAt (u y) k) (fun y => extent (u y)) (fun y => tempAt (u y))
      (fun y => frontier (u y) rev (j y) (i y)) := by
  refine ⟨flagRow_frozen (u:=u) t (flagsAt_frozen t) hi, ?_, ?_, ?_⟩
  · exact fun y => flagRow_before_temp (u y) (bound y)
  · intro y
    exact .inr ((slotAt_before_flags (u y) hk).trans (Nat.le_add_right ..))
  exact fun y => (h y).flags (i y) (bound y)

end
end BSV2.RAM.GridRun.Job.WideJob

