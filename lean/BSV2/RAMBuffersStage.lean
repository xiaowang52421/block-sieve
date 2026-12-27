import BSV2.RAMBuffersBasic

/-! A live sparse stage supplies all addresses and the separate projection workspace. -/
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
namespace Stage
variable (W : Stage Γ u F c j)

def scope (t : Live Γ Δ g) : Stage Δ (fun y => u (g y)) F c (fun y => j (g y)) :=
  ⟨W.layer.scope t,fun _ => W.bound _,fun _ => W.cap _⟩

def space (H : ∀ y, Stores (u y) rev (j y) (C y) (Γ.mem y)) :
    ProjectionSpace Γ u F c j (fun y => tempAt (u y)) :=
  ⟨W.layer,tempAt_frozen W.layer.live,
    fun y => (baseAt_le_slotAt (u y) 8).trans (flagsAt_le_tempAt (u y)),
    W.bound,W.cap,fun y => (H y).1.prior⟩

def edge (ha : a < 8) (hk : k < 8) (ne : a ≠ k) (hd : ∀ y, C y a = some (D y))
    (H : ∀ y, Stores (u y) rev (j y) (C y) (Γ.mem y)) :
    EdgeSpace Γ u (fun y => slotAt (u y) a) (fun y => slotAt (u y) k)
      (fun y => tempAt (u y)) D :=
  ⟨W.layer.live,slotAt_frozen W.layer.live a,slotAt_frozen W.layer.live k,
    tempAt_frozen W.layer.live,
    fun y => (slotAt_before_flags (u y) ha).trans (flagsAt_le_tempAt (u y)),
    fun y => (slotAt_before_flags (u y) hk).trans (flagsAt_le_tempAt (u y)),
    fun y => slotAt_separate (u y) ne,fun y => (H y).2 a ha (D y) (hd y)⟩

end Stage

end WideJob
end

end BSV2.RAM.Main.Job
