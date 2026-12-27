import BSV2.RAMMainBucket

/-! No asymptotic frequency assumption is needed for the address layout.
The rounded lane count also covers a final partial group. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section

def packed (x : Job p d b) := Switch.bands (p^(d+1)) x.n x.P

theorem packed_eq (x : Job p d b) : x.packed=x.packet*x.cells :=
  Nat.mul_assoc .. 

theorem packed_bound (x : Job p d b) : 4*x.packed ≤ gap x.n := by
  have hl := lanes_pos (p^(d+1)) (H x.n)
  have hw : x.packed ≤ x.span*x.lanes := by
    calc
      _ ≤ x.P.N*(Boundary.chunks x.P.r x.lanes*x.lanes*(H x.n+3))*x.P.e :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Gen.chunks_bound hl)
          (Nat.mul_le_mul_right _ (chunk_cover x.P.r hl)))
      _ = x.span*x.lanes := by unfold span RowMem.count; ring
  have hs := x.span_bound.trans (Nat.mul_le_mul x.large (Nat.sqrt_le_self _))
  have hu : x.lanes ≤ x.n := (lanes_height ..).trans x.height_bound
  refine (Nat.mul_le_mul_left 4 (hw.trans (Nat.mul_le_mul hs hu))).trans ?_
  unfold gap
  nlinarith only [Nat.zero_le (x.n^4),Nat.zero_le (x.n^3),Nat.zero_le (x.n^2),Nat.zero_le x.n]

theorem packet_pos (x : Job p d b) : 0<x.packet :=
  Nat.pos_of_mul_pos_right (x.P.periodPos.trans_le (chunk_cover _ (lanes_pos ..)))

theorem panel_bound (x : Job p d b) : x.panelSize ≤ gap x.n := by
  rw [panel_eq]
  have h := x.packed_bound
  rw [packed_eq] at h
  exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ x.packet_pos)).trans h

theorem packed_room (x : Job p d b) {j k : ℕ} (hj : j<k) :
    block x.n j + x.packed ≤ block x.n k :=
  (Nat.add_le_add_left (show x.packed ≤ gap x.n by have := x.packed_bound; omega) _).trans
    (Recovery.block_room x.n hj)

theorem panel_room (x : Job p d b) : block x.n 13+x.panelSize ≤ block x.n 14 :=
  (Nat.add_le_add_left x.panel_bound _).trans (Recovery.block_room _ (by decide))

theorem offset_start (x : Job p d b) (j : ℕ) (r : x.Index) :
    block x.n j ≤ x.offset j r := Nat.le_add_right ..

theorem offset_end (x : Job p d b) (j : ℕ) (r : x.Index) :
    x.offset j r+x.cells ≤ block x.n j+x.packed := by
  rw [packed_eq]
  exact Freq.row_end _ _ r.isLt

theorem offset_next (x : Job p d b) (j : ℕ) {r s : x.Index} (h : r.val<s.val) :
    x.offset j r+x.cells ≤ x.offset j s := Freq.row_end _ _ h

theorem cell_cap : Frozen (frame p d b) cells := config.length.mul shape.rank

theorem bucketAddr (t : Live (frame p d b) Γ f) (j : ℕ) {r : ∀ x, (f x).Index}
    (hr : Frozen Γ (fun x => (r x).val)) :
    Frozen Γ (fun x => (f x).offset j (r x)) :=
  ((gapAt j).scope t).add (hr.mul (cell_cap.scope t))

end

end BSV2.RAM.Main.Job
