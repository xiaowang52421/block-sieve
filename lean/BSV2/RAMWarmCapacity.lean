import BSV2.RAMWarmArgs
import BSV2.RAMFactoryWhole
import BSV2.GenGroupComplete

/-! A single polynomial address bound works for all layers of the design.
Every valid provider meets the replay preconditions beyond one threshold. -/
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

open Filter
variable {F : Provider (p^(d+1))} {c h : ℕ} {rev : Bool} {i : ℕ}

structure Capacity (F : Provider (p^(d+1))) (c h : ℕ) (z : WideJob p d b) : Prop where
  ready : F.Calibrated z.val.n z.val.S c (Slice.degree F c) h 4 (axes z)
    (strideAt z) (points z) (rankAt z) (clockAt z)
  base : baseAt z ≤ (z.val.n+2)^c
  packs : z.val.packs ≤ (z.val.n+2)^c

theorem Capacity.location {z : WideJob p d b} (q : Capacity F c h z) :
    Slice.Placement F z.val.n z.val.S c (Slice.degree F c) (baseAt z)
      (axes z) (strideAt z) (points z) (rankAt z) (clockAt z) z.val.packs :=
  Slice.place q.ready (le_max_right ..) q.base q.packs

theorem capacity (b : ℕ) (v : F.Valid) (h : ℕ) :
    ∃ c B, ∀ z : WideJob p d b, B ≤ z.val.n → Capacity F c h z := by
  obtain ⟨c,hc⟩ := ((origin (p:=p) (d:=d) (b:=b)).num.wide.add shape.lines.num.wide)
  obtain ⟨B,hB⟩ := eventually_atTop.1 (v.for_design c h)
  refine ⟨c,B,fun z hz => ⟨?_,(Nat.le_add_right ..).trans (hc z.val),
    (Nat.le_add_left ..).trans (hc z.val)⟩⟩
  have q := hB _ hz _ z.val.ok.resolution (Slice.degree F c) (le_max_left ..)
    p d _ z.val.ok.smooth z.val.design (axes z) (axes_le z) (strideAt z) (min_le_right ..)
  have er : rankAt z=z.val.U := (rank_shift z).symm
  rw [number,er]
  exact q

end WideJob
end

end BSV2.RAM.Main.Job
