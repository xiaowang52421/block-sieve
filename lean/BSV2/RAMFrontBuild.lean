import BSV2.RAMFrontLoop

/-! Starting from the actual input bitmap and chart, materialize the entire schedule of frontier bitmaps while preserving lower memory. -/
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
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

variable {rev : Bool} {base i j : X → ℕ}
variable [Fact (1<p^(d+1))]

theorem SparseLayer.buildRows (L : SparseLayer Γ u F j)
    (hb : Frozen Γ base) (hh : ∀ y, baseAt (u y) ≤ base y)
    (ht : ∀ y, Directions (Γ.mem y) (tableAt (u y)) (chart (u y)))
    (hm : ∀ y, (u y).val.Mask rev (j y) (block (u y).val.n 13) (Γ.mem y)) :
    Work Γ (fun y => points (u y) + rowFee F (u y) rev (j y)) (fun y w =>
      Above (base y) (Γ.mem y) w ∧
      FlagRows (u y) rev (j y) (base y) (sectionProgram (u y)).length w) := by
  refine (prepare_flags (u:=u) (j:=j) rev L.live hb ht hm hh).seq
    (S:=fun y => rowFee F (u y) rev (j y)) ?_
  intro Y Δ f t H
  have init (y : Y) : FlagRows (u (f y)) rev (j (f y)) (base (f y)) 0 (Δ.mem y) := by
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk,flagRow_zero,frontier_zero]
    exact (H y).2
  refine ((L.scope t).rows (hb.scope t) init).post ?_
  intro y w hw
  exact ⟨(Above.of_keeps (H y).1 le_rfl).trans hw.1,hw.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
