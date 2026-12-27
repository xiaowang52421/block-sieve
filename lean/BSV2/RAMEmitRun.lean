import BSV2.RAMEmitDispatch
import BSV2.RAMTrackRun
import BSV2.RAMEdgeNormal

/-! End-to-end computation on an indexed synchronized step, for both the frontier and the numerical accumulator. -/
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
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {j : X → ℕ} [Fact (1<p^(d+1))]
variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

omit [Fact (1<p^(d+1))] in
theorem view_commit (v : View Γ Δ g) (loc dst size : X → ℕ) (i : Y) :
    Commit (loc (g i)) (dst (g i)) (size (g i)) (Γ.mem (g i)) (Δ.mem i) := by
  rw [v.memory]
  exact Commit.refl _ _ _ _

theorem Round.advance (L : Round Γ u j s) (T : Trail Γ u addr dst loc U) :
    Scaled Γ (fun i => limit (u i).val.n) (fun i => scanFee (u i) (s i) (U i) 0)
      (fun i w => MarkingSet (u i) (dst i) (loc i)
        (Row.advance (sectionStep (u i) (j i) (L.valid i)).plan (s i) (U i)) (Γ.mem i) w) := by
  refine L.dispatch ?_
  intro Y Δ f v N
  have A := T.scope v.live (view_commit v loc dst (fun i => points (u i)))
  unfold scheduled at N
  refine (A.run N).post ?_
  intro i w h
  rw [v.memory] at h
  exact h

theorem Round.normal (L : Round Γ u j s) (adj : Bool)
    (E : EdgeSpace Γ u src dst loc D) (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U)
    (old : ∀ i, Groups (code (u i)) (Γ.mem i) (dst i) (A₀ i)) :
    Scaled Γ (fun i => limit (u i).val.n) (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i w => Updating (u i) (dst i) (loc i)
        (A₀ i + normalPlate adj (u i) (sectionStep (u i) (j i) (L.valid i)).plan (s i) (sectionStep (u i) (j i) (L.valid i)).act (U i) (D i)) (Γ.mem i) w) := by
  refine L.dispatch ?_
  intro Y Δ f v N
  have spare := view_commit v loc dst (fun i => extent (u i))
  have A := E.scope v.live spare
  unfold scheduled at N
  have h := A.normal adj N (F.scope v.live spare)
  refine (h.apply (A₀:=fun i => A₀ (f i)) (fun i => by rw [v.memory];exact old _)).post ?_
  intro i w hw
  rw [v.memory] at hw
  exact hw

end WideJob
end

end BSV2.RAM.Main.Job
