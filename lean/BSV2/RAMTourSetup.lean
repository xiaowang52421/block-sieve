import BSV2.RAMTourSum

/-! Register and space contracts for all scale requests issued during the sweep. -/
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
open RowMem
variable {src : X → ℕ}

structure TourSpace (F : Provider (p^(d+1))) (c h : ℕ)
    (z : WideJob p d b) (v : Request) (β a : ℕ) : Prop where
  start : baseAt z ≤ a
  pos : 0 < β
  bound : β ≤ H z.val.n
  cap : Capacity F c h z
  room : ∀ i ∈ validScales (axes z) (ell z.val.n) β, FitsPass c z (dispatch z v β i) β a

structure Tour (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request)
    (s loc src dst : X → ℕ) (F : Provider (p^(d+1))) (c h : ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  req : Express Γ q
  beta : Frozen Γ s
  address : Frozen Γ loc
  input : Frozen Γ src
  output : Frozen Γ dst
  source : ∀ y, src y + extent (u y) ≤ loc y
  target : ∀ y, dst y + extent (u y) ≤ loc y
  space : ∀ y, TourSpace F c h (u y) (q y) (s y) (loc y)

def Tour.scope (T : Tour Γ u q s loc src dst F c h) (r : Live Γ Δ g) :
    Tour Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y))
      (fun y => loc (g y)) (fun y => src (g y)) (fun y => dst (g y)) F c h :=
  ⟨T.live.trans r,T.req.scope r,T.beta.scope r,T.address.scope r,T.input.scope r,
    T.output.scope r,fun _ => T.source _,fun _ => T.target _,fun _ => T.space _⟩

omit [Fact (1<p^(d+1))] in
theorem positive_marker (G L β i : ℕ) :
    0 < scaleWeight G L β i ↔ i ∈ validScales G L β := by
  unfold scaleWeight
  split
  · next h => exact iff_of_true (SparseCount.need_pos ..) h
  · next h => exact iff_of_false (Nat.lt_irrefl 0) h

end WideJob
end

end BSV2.RAM.Main.Job
