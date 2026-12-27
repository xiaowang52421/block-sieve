import BSV2.RAMBuffersMeter

/-! Projected writes initialize the destination before their additive pass. Projection fees include the complete scale loop. -/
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

variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}
variable {lo hi ref : X → ℕ}
variable [Fact (1<p^(d+1))]
namespace Meter
variable (M : Meter Γ u F c j)
include M

theorem accumulate (tr adj : Bool) (ha : a < 8) (hk : k < 8) (ne : a ≠ k)
    (hl : Frozen Γ lo) (hh : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) (hd : ∀ y, C y a = some (D y))
    (hA : ∀ y, C y k = some (A₀ y)) :
    Transition Γ u rev j C (fun y => putAt (C y) k
      (A₀ y + cutAt (u y) (j y) (lo y) (hi y) (ref y) (ht y) tr adj (D y)))
      (fun y => pieceFee F (u y) (j y)) :=
  (M.toStage.addClip tr adj ha hk ne hl hh hr ht hd hA).mono fun y => (M.bill y).projection_le _

theorem project (tr adj : Bool) (ha : a < 8) (hk : k < 8) (ne : a ≠ k)
    (hl : Frozen Γ lo) (hh : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C (fun y => putAt (C y) k
      (cutAt (u y) (j y) (lo y) (hi y) (ref y) (ht y) tr adj (D y)))
      (fun y => pieceFee F (u y) (j y)) := by
  have z := M.zero (rev:=rev) (C:=C) hk
  have r y : putAt (C y) k 0 a = some (D y) := by simp [putAt,ne,hd y]
  have w y : putAt (C y) k 0 k = some (0 : Plate (u y)) := by simp [putAt]
  have p := M.accumulate (rev:=rev) (C:=fun y => putAt (C y) k 0) (A₀:=fun _ => 0)
    tr adj ha hk ne hl hh hr ht r w
  refine (z.chain p).congr ?_
  intro y
  funext m
  by_cases h : m = k <;> simp [putAt,h]

end Meter

end WideJob
end

end BSV2.RAM.Main.Job
