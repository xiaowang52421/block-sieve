import BSV2.RAMEdgeSpec
import BSV2.LunaReachWide

/-! Read a frozen phase and candidate into the preparatory calculation model without granting an oracle for grid operations. -/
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

open SparseCount (choices codeDecode)
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {Ξ : Scope X}

structure Phase (Γ : Frame X) (u : X → WideJob p d b) (r s : X → ℕ) where
  live : Live (frame p d b) Γ (fun i => (u i).val)
  ref : Frozen Γ r
  tick : ∀ i, r i < clockAt (u i)
  beta : Frozen Γ s
  small : ∀ i, s i ≤ H (u i).val.n
  count : Frozen Γ (fun i => moveCount (u i) (s i))

def Phase.scope (L : Phase Γ u r s) (v : Live Γ Δ g) :
    Phase Δ (fun i => u (g i)) (fun i => r (g i)) (fun i => s (g i)) :=
  ⟨L.live.trans v,L.ref.scope v,fun _ => L.tick _,L.beta.scope v,fun _ => L.small _,
    L.count.scope v⟩

structure Query (Ξ : Scope X) (u : X → WideJob p d b) (r s : X → ℕ)
    (a : ∀ i, Fin (points (u i))) (w : ∀ i, Fin (moveCount (u i) (s i))) where
  link : Link (wideEnv p d b) Ξ u
  ref : Calc Ξ r
  tick : ∀ i, r i < clockAt (u i)
  beta : Calc Ξ s
  small : Short Ξ.toFrame s
  width : Wide Ξ.toFrame (fun i => moveCount (u i) (s i))
  address : Calc Ξ (fun i => (a i).val)
  digit : Calc Ξ (fun i => (w i).val)

def Phase.query (L : Phase Γ u r s) (hl : Wide Γ loc)
    (ha : Frozen Γ (fun i => (a i).val)) (hw : Frozen Γ (fun i => (w i).val)) :
    Query (((warm p d b).view L.live).openAt hl) u r s a w := by
  let V := (warm p d b).view L.live
  let e := liftTo (u:=u) L.live hl
  exact ⟨e,(V.read hl L.ref).calc,L.tick,(V.read hl L.beta).calc,
    (e.short ((widen p d b).short (height_short (p:=p) (d:=d) (b:=b)))).mono L.small,
    (V.read hl L.count).calc.wide,(V.read hl ha).calc,(V.read hl hw).calc⟩

end WideJob
end

end BSV2.RAM.Main.Job
