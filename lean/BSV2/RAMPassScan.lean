import BSV2.RAMPassFee

/-! Run the in-place stack of sampled segments from the packed tray while preserving the resident tables. -/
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

abbrev BundleInput (z : WideJob p d b) (v : Request) (β : ℕ) := Blocks z v (blockCount z v β)

def Loaded (z : WideJob p d b) (v : Request) (β a : ℕ) (D : BundleInput z v β) (m : Mem) :=
  Tray z v (trayAt z v β a) D m

def Scanning (z : WideJob p d b) (v : Request) (β a : ℕ) (D : Expanded z v) (m : Mem) :=
  Stack z (v.expand (aux z v)) (stackAt z v β a) D m

def Progressing (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  Above (trayAt z v β a)

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem scan (F : Provider (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Scanning (u y) (q y) (s y) (loc y) (Y₀ y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Scanning (u y) (q y) (s y) (loc y) (sweepOn (u y) (q y) adj (Y₀ y)) w) := by
  refine use_within (A:=2) ((series_run (u:=u)
    (q:=fun y => {(q y).expand (aux (u y) (q y)) with adj:=adj}) (D:=Y₀)
    H.live (H.tracks adj) (fun y => (H.room y).scans (e y) adj) hc
    (fun y => (H.data y).count) H.stack hd).post ?_) (fun y => within_scan F h _ _ adj)
  exact fun y _ hw => ⟨hw.1.lower (stack_after ..),hw.2⟩

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
