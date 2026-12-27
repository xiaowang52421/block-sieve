import BSV2.RAMSampleAddress

/-! Generate a fresh interval and stage exactly the requested number of groups
from lower memory. The input can be a distinct coded evaluation on every call. -/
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

theorem stage (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + volume (u y) (q y)) (fun y w =>
      Above (q y).origin (Γ.mem y) w ∧ Records c (u y) (q y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (D y)) := by
  refine (compile_request (u:=u) h t e ok).seq (S:=fun y => volume (u y) (q y)) ?_
  intro Y Δ g v hw
  let f y := u (g y)
  have keep y : Above (q (g y)).origin (Γ.mem (g y)) (Δ.mem y) := by
    obtain ⟨_,hk⟩ := (hw y).1
    exact Above.of_keeps hk ((q _).order c _).1
  have q₀ := Work.copy_groups (C:=fun y => code (f y)) (D:=fun y => D (g y))
    (hs.scope v) ((e.data (u:=u) c t).scope v) (e.groups v)
    (point_count (u:=f) (t.trans v)) (order_fast (u:=f) (t.trans v)) ((t.trans v).wide (bitSpace _))
    (fun y => (hd (g y)).retain fun _ _ he => (keep y).read (he.trans_le (bound _)))
    (fun y => .inl ((bound (g y)).trans
      (((q (g y)).order c _).1.trans ((q (g y)).order c _).2)))
  refine q₀.post ?_
  intro y w hv
  have a := (q (g y)).order c (f y).val.n
  exact ⟨(keep y).trans (.of_keeps hv.1 (a.1.trans a.2)),
    (hw y).2.preserve (ok _) (qc _) hv.1,hv.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
