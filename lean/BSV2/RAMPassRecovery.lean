import BSV2.RAMPassScan

/-! Use the sparse table before an adjoint scan and after a forward scan, keeping all lower addresses. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem recover (F : Provider (p^(d+1))) (h : ℕ) 
    (hd : ∀ y, Scanning (u y) (q y) (s y) (loc y) (Y₀ y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).receive (Y₀ y)) w) := by
  refine within_pass (A:=6) ((receive_run (u:=u) (e:=e) (D:=Y₀) H.live H.dims H.sheet
    (fun y => (H.data y).paths) (fun y => (H.data y).sheet)
    (fun y => (H.room y).tray.le) (fun _ => le_rfl)
    H.stack H.tray H.req.groups hd (fun _ => .inr le_rfl)).post ?_) (fun y => ((e y).sheet_fees F).1)
  exact fun _ _ hw => ⟨⟨_,hw.1⟩,hw.2⟩

theorem inject (F : Provider (p^(d+1))) (h : ℕ) 
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Scanning (u y) (q y) (s y) (loc y) ((e y).sendRows (D y)) w) := by
  refine within_pass (A:=6) ((sendRows_run (u:=u) (e:=e) (D:=D) H.live H.dims H.sheet
    (fun y => (H.data y).paths) (fun y => (H.data y).sheet)
    (fun y => (H.room y).tray.le.trans (stack_after ..)) (fun _ => stack_after ..)
    H.tray H.stack H.req.groups hd (fun _ => .inl le_rfl)).post ?_) (fun y => ((e y).sheet_fees F).2)
  exact fun _ _ hw => ⟨Above.of_keeps hw.1 (stack_after ..),hw.2⟩

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
