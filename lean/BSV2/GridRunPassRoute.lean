import BSV2.GridRunPassPackets
import BSV2.LunaMovesGridExecution

/-! Assemble the forward code, scan and decode. The reversed command runs the three transposed operations in the opposite order. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

section
namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem recover (F : Kernel (p^(d+1))) (h : ℕ) 
    (hd : ∀ y, Scanning (u y) (q y) (s y) (loc y) (Y₀ y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).receive (Y₀ y)) w) := by
  refine within_pass (A:=6) ((receive_run (u:=u) (e:=e) (D:=Y₀) H.live H.dims H.sheet
    (fun y => (H.data y).paths) (fun y => (H.data y).sheet)
    (fun y => (H.room y).tray.le) (fun _ => le_rfl)
    H.stack H.tray H.req.groups hd (fun _ => .inr le_rfl)).post ?_) (fun y => ((e y).sheet_fees F).1)
  exact fun _ _ hw => ⟨⟨_,hw.1⟩,hw.2⟩

theorem inject (F : Kernel (p^(d+1))) (h : ℕ) 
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
end

section
namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem front [Fact (1<p^(d+1))] (F : Kernel (p^(d+1))) (h : ℕ) (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).front (D y)) w) := by
  refine (H.encode (D:=D) F h hd).chain ?_
  intro Y Δ f t H₁
  let K := H.advance t (fun y => (H₁ y).1)
  let Ys y := packets (D (f y))
  refine (K.scan (Y₀:=Ys) F h false (fun _ => hc _) (fun y => (H₁ y).2)).chain ?_
  intro Z Θ g r H₂
  let M := K.advance r (fun z => (H₂ z).1)
  refine (M.recover (Y₀:=fun z => sweepOn (u (f (g z))) (q (f (g z))) false (Ys (g z)))
    F h (fun z => (H₂ z).2)).post ?_
  intro z w hw
  exact ⟨Above.trans (H₁ (g z)).1 (Above.trans (H₂ z).1 hw.1),hw.2⟩

theorem back [Fact (1<p^(d+1))] (F : Kernel (p^(d+1))) (h : ℕ) (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).back (D y)) w) := by
  refine (H.inject (D:=D) F h hd).chain ?_
  intro Y Δ f t H₁
  let K := H.advance t (fun y => (H₁ y).1)
  let Ys y := (e (f y)).sendRows (D (f y))
  refine (K.scan (Y₀:=Ys) F h true (fun _ => hc _) (fun y => (H₁ y).2)).chain ?_
  intro Z Θ g r H₂
  let M := K.advance r (fun z => (H₂ z).1)
  refine (M.pull (Y₀:=fun z => sweepOn (u (f (g z))) (q (f (g z))) true (Ys (g z)))
    F h (fun z => (H₂ z).2)).post ?_
  intro z w hw
  exact ⟨Above.trans (H₁ (g z)).1 (Above.trans (H₂ z).1 hw.1),hw.2⟩

end Pass
end

section
namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem run [Fact (1<p^(d+1))] (F : Kernel (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) ((e y).routed adj (D y)) w) := by
  cases adj
  · exact H.front F h hc hd
  exact H.back F h hc hd

end Pass
end

end WideJob
end

end BSV2.RAM.GridRun.Job
