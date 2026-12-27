import BSV2.RAMEdgeSource

/-! A full sparse numeric scan, including unmarked addresses, rejected candidates, both rank loops and the physical lanes. -/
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
variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

def scanned (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  ∑ a : Fin (points z), selectedBlock adj z P M β S D a

theorem EdgeSpace.scan (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U) :
    Accrues Γ u dst loc (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i => scanned adj (u i) (P i) (M i) (s i) (U i) (D i)) := by
  let K i a := selectedBlock adj (u i) (P i) (M i) (s i) (U i) (D i) a
  let V i (a : Fin (points (u i))) := if (code (u i)).symm a ∈ U i then
    ∑ _ : Fin (moveCount (u i) (s i)), ((u i).val.packs+1) else 0
  refine (Accrues.sum (u:=u) (U:=V) (K:=K) (point_count (u:=u) E.live) ?_).mono
    (fun i => (scanFee_exact (u i) (s i) (U i) (u i).val.packs).le)
  intro Y Δ f t H a ha
  exact (E.scope t H).select (a:=a) adj (N.scope t) (F.scope t H) ha

end WideJob
end

end BSV2.RAM.Main.Job
