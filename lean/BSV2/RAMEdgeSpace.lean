import BSV2.RAMEdgeBind
import BSV2.LunaSpaceScatter

/-! Read a separate plate below scratch and perform an actual update on every pack. -/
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

structure EdgeSpace (Γ : Frame X) (u : X → WideJob p d b) (src dst loc : X → ℕ)
    (D : ∀ y, Plate (u y)) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  read : Frozen Γ src
  write : Frozen Γ dst
  temp : Frozen Γ loc
  lo : ∀ y, src y + extent (u y) ≤ loc y
  hi : ∀ y, dst y + extent (u y) ≤ loc y
  sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y))
  input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)

namespace EdgeSpace
variable (E : EdgeSpace Γ u src dst loc D)
include E

def scope (t : Live Γ Δ g)
    (h : ∀ y, Commit (loc (g y)) (dst (g y)) (extent (u (g y))) (Γ.mem (g y)) (Δ.mem y)) :
    EdgeSpace Δ (fun y => u (g y)) (fun y => src (g y)) (fun y => dst (g y))
      (fun y => loc (g y)) (fun y => D (g y)) :=
  ⟨E.live.trans t,E.read.scope t,E.write.scope t,E.temp.scope t,fun _ => E.lo _,
    fun _ => E.hi _,fun _ => E.sep _,fun y => (h y).preserve (E.input _) (E.lo _) (E.sep _)⟩

theorem add (x y : ∀ i, AddressAt (u i)) (j k : ∀ i, Fin (rankAt (u i)))
    (c : X → ZMod (p^(d+1)))
    (hx : Frozen Γ (fun i => (code (u i) (x i)).val))
    (hy : Frozen Γ (fun i => (code (u i) (y i)).val))
    (hj : Frozen Γ (fun i => (j i).val)) (hk : Frozen Γ (fun i => (k i).val))
    (hc : Frozen Γ (fun i => (c i).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => scatter (u i) (x i,k i) (y i,j i) (c i) (D i)) := by
  intro Y Δ f t A H
  have L := E.scope t (fun i => (H i).1)
  have h := scatter_plate L.live L.read L.write (fun i => x (f i)) (fun i => y (f i))
    (fun i => j (f i)) (fun i => k (f i)) (fun i => c (f i)) (hx.scope t) (hy.scope t)
    (hj.scope t) (hk.scope t) (hc.scope t) (fun i => D (f i)) A L.input (fun i => (H i).2) L.sep
  exact (Scaled.lift _ h).post fun i _ hw =>
    ⟨⟨_,⟨0,Keeps.refl _ _ _⟩,hw.1⟩,hw.2⟩

end EdgeSpace

end WideJob
end

end BSV2.RAM.Main.Job
