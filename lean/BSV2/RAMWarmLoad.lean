import BSV2.RAMWarmBridge

/-! Read one live layer, test its support in source numbering, and write the
input of the generated tensor algorithm. -/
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

def safe (z : WideJob p d b) (r a : ℕ) :=
  block z.val.n 13 + z.val.P.N ≤ r ∧ r + (z.val.P.N+points z) ≤ a

theorem below (z : WideJob p d b) {j : ℕ} (hi : i<13) (hj : j<H z.val.n+3) :
    z.val.layerBase i j + z.val.packs*(z.val.P.N*z.val.U) ≤ block z.val.n 13 := by
  rw [← layer_bytes]
  exact (z.val.layer_end i ⟨j,hj⟩).trans (z.val.row_room hi)

theorem load (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i<13) (hj : Frozen Γ j) (he : ∀ y, j y<H (u y).val.n+3)
    (hr : Frozen Γ r) (ha : Frozen Γ a) (hs : ∀ y, safe (u y) (r y) (a y))
    (ht : ∀ y, Directions (Γ.mem y) (r y) (chart (u y)))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y))
    (hd : ∀ y, (u y).val.LayerStored (Γ.mem y) i (j y) (A y)) :
    Work Γ (fun y => (u y).val.layerSize) (fun y w =>
      Keeps (a y) (u y).val.layerSize (Γ.mem y) w ∧
      Groups (code (u y)) w (a y) (input (u y) rev (j y) (A y))) := by
  have q := Work.enter (e:=fun y => chart (u y))
    (D:=fun y => (u y).val.rolled (A y)) (S:=fun y => (u y).val.support rev (j y))
    rev (layer_ptr i t hj) ha hr ((gapAt 13).scope t)
    (shape.lines t) (shape.cols.scope t) (point_count (u:=u) t)
    (shape.rank.scope t) (width.scope t) (t.wide (bitSpace _))
    ht (fun y => layer_packed.mp (hd y)) hm (fun y => .inl (hs y).2)
    (fun y => .inl ((below (u y) hi (he y)).trans
      ((Nat.le_add_right ..).trans ((hs y).1.trans ((Nat.le_add_right ..).trans (hs y).2)))))
    (fun y => .inl ((hs y).1.trans ((Nat.le_add_right ..).trans (hs y).2)))
  refine (q.post ?_).mono fun y => (full_size (u y)).le
  intro y w hw
  refine ⟨?_,RAM.Rows.inbound (e:=access (u y)) (C:=code (u y))
    (D:=(u y).val.rolled (A y)) (skip:=rev) (S:=(u y).val.support rev (j y))
    (rank_shift (u y)) hw.2⟩
  exact hw.1.subset le_rfl (Nat.add_le_add_left (full_size _).le _)

end WideJob
end

end BSV2.RAM.Main.Job
