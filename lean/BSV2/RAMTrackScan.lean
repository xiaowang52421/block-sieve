import BSV2.RAMTrackSource

/-! The full bitmap scan pays one probe per address plus all candidate visits at active sources. -/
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

def selectArrivals (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) (a : Fin (points z)) : Finset (AddressAt z) :=
  if (code z).symm a ∈ S then arrivals z P β a else ∅

def reached (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (S : Finset (AddressAt z)) := univ.biUnion (selectArrivals z P β S)

theorem Trail.select (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s)
    (ha : Frozen Γ (fun i => (a i).val)) :
    MarksSet Γ u dst loc (fun i => if (code (u i)).symm (a i) ∈ U i then
      ∑ _ : Fin (moveCount (u i) (s i)), (0+1:ℕ) else 0)
      (fun i => selectArrivals (u i) (P i) (s i) (U i) (a i)) := by
  refine MarksSet.guard (P:=fun i => (code (u i)).symm (a i) ∈ U i)
    (R:=fun i => ∑ _ : Fin (moveCount (u i) (s i)), (0+1:ℕ))
    (S:=fun i => arrivals (u i) (P i) (s i) (a i)) ?_ ?_
  · intro Y Δ f t H
    exact (T.flags.scope t H).test (a:=fun i => a (f i)) (ha.scope t)
  intro Y Δ f t H _
  exact (T.scope t H).mark (a:=fun i => a (f i)) (N.scope t) (ha.scope t)

theorem Trail.scan (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s) :
    MarksSet Γ u dst loc (fun i => scanFee (u i) (s i) (U i) 0)
      (fun i => reached (u i) (P i) (s i) (U i)) := by
  let K i := selectArrivals (u i) (P i) (s i) (U i)
  let V i (a : Fin (points (u i))) := if (code (u i)).symm a ∈ U i then
    ∑ _ : Fin (moveCount (u i) (s i)), (0+1:ℕ) else 0
  refine (MarksSet.biUnion (u:=u) (U:=V) (K:=K) (point_count (u:=u) T.live) ?_).mono
    (fun i => (scanFee_exact (u i) (s i) (U i) 0).le)
  intro Y Δ f t H a ha
  exact (T.scope t H).select (a:=a) (N.scope t) ha

end WideJob
end

end BSV2.RAM.Main.Job
