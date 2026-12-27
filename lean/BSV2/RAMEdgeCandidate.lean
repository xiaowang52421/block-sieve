import BSV2.RAMEdgeBlock

/-! The candidate loop pays for the membership decision on both branches and generates the destination only on acceptance. -/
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

def contribution (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (D : Plate z) (a : Fin (points z)) (w : Fin (moveCount z β)) :=
  if visits z P β a w then
    edgeBlock adj z M D ((code z).symm a) (moved z P β a w) else 0

theorem EdgeSpace.candidate (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (ha : Frozen Γ (fun i => (a i).val)) (hw : Frozen Γ (fun i => (w i).val)) :
    Accrues Γ u dst loc (fun i => (u i).val.packs)
      (fun i => contribution adj (u i) (P i) (M i) (s i) (D i) (a i) (w i)) := by
  let T i := visits (u i) (P i) (s i) (a i) (w i)
  let b i := moved (u i) (P i) (s i) (a i) (w i)
  let K i := edgeBlock adj (u i) (M i) (D i) ((code (u i)).symm (a i)) (b i)
  refine (Accrues.detect (P:=T) (B:=K) (R:=fun i => (u i).val.packs)
    (N.test (.refl Γ) a w ha hw) E.temp E.hi ?_).mono (fun i => by split <;> omega)
  intro Y Δ f t H ok
  have L := E.scope t H
  have gen := N.dest t (fun i => a (f i)) (fun i => w (f i)) (ha.scope t) (hw.scope t) ok
  have m := N.matrix t (fun i => a (f i)) (fun i => w (f i)) (ha.scope t) (hw.scope t) ok
  refine Accrues.bind gen L.temp L.hi (point_wide (u:=fun i => u (f i)) L.live
    (fun i => b (f i))) ?_
  intro Z Θ g r G hb
  exact (L.scope r G).block adj (m.scope r) ((point_frozen (a:=a) ha).scope (t.trans r)) hb

end WideJob
end

end BSV2.RAM.Main.Job
