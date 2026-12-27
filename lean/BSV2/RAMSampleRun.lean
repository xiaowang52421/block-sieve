import BSV2.RAMSampleStage

/-! Call the generated segment with the computed arguments. Everything below
the selected origin, including the entire encoded input and the axis count, survives. -/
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

def expense (op : Slice.Mode) (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b)
    (v : Request) :=
  (z.val.cold h+volume z v)+charge op F h z v

theorem invoke (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y)) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y)) :
    Work Γ (fun y => expense op F h (u y) (q y)) (fun y w =>
      Above (q y).origin (Γ.mem y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (response op (u y) (q y) (D y))) := by
  refine (stage (u:=u) (D:=D) t e ok qc hs bound hd).seq
    (S:=fun y => charge op F h (u y) (q y)) ?_
  intro Y Δ f r hw
  have k := run (u:=fun y => u (f y)) op (t.trans r) (e.scope r)
    (fun y => ok (f y)) (fun y => qc (f y))
    (fun y => ((hw y).1.count (ok _)).trans (g _)) (fun y => (hw y).2.1)
    (fun y => D (f y)) (fun y => (hw y).2.2)
  exact k.post fun y _ hv => ⟨(hw y).1.trans ⟨_,hv.1⟩,hv.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
