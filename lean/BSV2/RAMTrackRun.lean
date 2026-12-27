import BSV2.RAMTrackValue

/-! From arbitrary old contents, zero the destination bitmap and populate it by exactly one reachability step. -/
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

open SparseCount (choices codeDecode)
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

theorem Trail.run (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s) :
    Scaled Γ (fun i => limit (u i).val.n) (fun i => scanFee (u i) (s i) (U i) 0)
      (fun i w => MarkingSet (u i) (dst i) (loc i)
        (Row.advance (P i) (s i) (U i)) (Γ.mem i) w) := by
  have clear := clearFlags (u:=u) (loc:=loc) T.write (point_count (u:=u) T.live)
  have beginScan := Scaled.lift (fun i => limit (u i).val.n) clear
  refine (beginScan.mono (S:=fun i => scanFee (u i) (s i) (U i) 0)
    (fun _ => Nat.le_add_right ..)).chain (fun _ => Nat.pow_pos (by decide)) ?_
  intro Y Δ f t H
  have step := T.scope t (fun i => (H i).1)
  have work := (step.scan (N.scope t)).apply (A₀:=fun _ => ∅) (fun i => (H i).2)
  refine work.post fun i w hw => ?_
  have h := (H i).trans hw
  rw [empty_union,reached_eq] at h
  exact h

end WideJob
end

end BSV2.RAM.Main.Job
