import BSV2.GridRunPassState
import BSV2.LunaMovesGridEncode
import BSV2.LunaMovesGridPull
import BSV2.LunaSectionGridSheetCoderBill

/-! The repeated Hankel transforms on actual tray addresses and their adjoints share the same pass budget. -/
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

theorem encode (F : Kernel (p^(d+1))) (h : ℕ) 
    (hd : ∀ y, Loaded (u y) (q y) (s y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Scanning (u y) (q y) (s y) (loc y) (packets (D y)) w) := by
  refine within_pass (A:=Hankel.slope (p^(d+1))) ((packets_run (u:=u) (e:=e) (D:=D)
    H.live H.req H.dims H.bank (fun y => (H.data y).bank) (fun y => (H.room y).groups)
    H.tray H.stack (fun _ => (Nat.le_add_right ..).trans (stack_after ..))
    (fun y => (H.room y).block_room) (fun y => (H.room y).scan_room) hd).post ?_)
    (fun y => ((e y).coder_cost F).1)
  exact fun _ _ hw => ⟨hw.1.lower (stack_after ..),hw.2⟩

theorem pull (F : Kernel (p^(d+1))) (h : ℕ) 
    (hd : ∀ y, Scanning (u y) (q y) (s y) (loc y) (Y₀ y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Loaded (u y) (q y) (s y) (loc y) (pullCode (s y) (Y₀ y)) w) := by
  exact within_pass (A:=Hankel.slope (p^(d+1))) (pullCode_run (u:=u) (e:=e) (D:=Y₀)
    H.live H.req H.dims H.bank (fun y => (H.data y).bank) (fun y => (H.room y).groups)
    H.stack H.tray (fun _ => Nat.le_add_right ..)
    (fun y => (H.room y).scan_room) (fun y => (H.room y).block_room) hd)
    (fun y => ((e y).coder_cost F).2)

end Pass
end

end WideJob
end

end BSV2.RAM.GridRun.Job
