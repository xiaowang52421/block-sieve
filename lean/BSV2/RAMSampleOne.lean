import BSV2.RAMSamplePrice

/-! Staging, installing the bank, generating the interval, scanning and
returning a distinct packet are all included in one bound. -/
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

variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]
variable {out : X → ℕ}

theorem one_scan (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y)) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y))
    (ho : Frozen Γ out) (endOut : ∀ y, out y+volume (u y) (q y)≤(q y).origin) :
    Work Γ (fun y => bill F h (u y) (q y)) (fun y w =>
      Commit (q y).origin (out y) (volume (u y) (q y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (out y) (response .scan (u y) (q y) (D y))) := by
  refine (commit (u:=u) (D:=D) .scan t e ok qc g hs bound hd ho endOut).cost (.const 4) ?_
  exact fun y => cost_ok F h (u y) (q y)

end WideJob
end

end BSV2.RAM.Main.Job
