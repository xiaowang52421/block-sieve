import BSV2.RAMPassPackets
import BSV2.RAMPassRecovery

/-! Full in-place execution for the already prepared scale. Both directions preserve the controls and all lower data. -/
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

theorem front (F : Provider (p^(d+1))) (h : ℕ) (hc : ∀ y, Capacity F c h (u y))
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

theorem back (F : Provider (p^(d+1))) (h : ℕ) (hc : ∀ y, Capacity F c h (u y))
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

end WideJob
end

end BSV2.RAM.Main.Job
