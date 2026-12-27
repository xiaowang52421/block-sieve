import BSV2.RAMExitSpace
import BSV2.LunaRateLayerCost

/-! The projection uses the actual interval request. The same analytical bound covers all choices of endpoints and orientations. -/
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

variable {lo hi ref j : X → ℕ} [Fact (1<p^(d+1))]

theorem projectionFee_le (F : Provider (p^(d+1))) (z : WideJob p d b)
    (j loc lo hi r : ℕ) (rev : Bool)
    (he : 16000 ≤ ell z.val.n) (ha : F.alpha z.val.n ≤ 1) (hs : sparseJ z j) :
    (bothFee F 4 z (projectRequest z loc lo hi r rev) (betaJ z j) : ℝ) ≤
      8*((ell z.val.n:ℝ)+1)*layerUnit F z j :=
  bothFee_layerUnit F z (projectRequest z loc lo hi r rev) j he ha hs

theorem ProjectionSpace.project (W : ProjectionSpace Γ u F c j loc)
    (rev adj : Bool) (E : EdgeSpace Γ u src dst loc D)
    (ha : Frozen Γ lo) (hb : Frozen Γ hi) (hr : Frozen Γ ref)
    (ht : ∀ y, ref y < clockAt (u y)) (safe : ∀ y, baseAt (u y) ≤ dst y)
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => bothFee F 4 (u y)
      (projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) (betaJ (u y) (j y))) (fun y w =>
      Ongoing (u y) (src y) (dst y) (loc y) (D y)
        (A₀ y + portion (u y) (projectRequest (u y) (loc y) (lo y) (hi y) (ref y) rev) adj
          (Coding.strip (rankAt (u y)) (SparseCount.abnormal (oddStep (u y) (ref y) (ht y)).plan
            (betaJ (u y) (j y)))) (D y)) (Γ.mem y) w) := by
  have T := W.tour rev E ha hb hr ht
  have h := T.project adj (fun y => (W.layer.sparse y).2.2) (fun y => ⟨safe y,E.sep y⟩)
    W.prior E.input old
  refine h.post ?_
  intro y w hw
  rw [project_outliers _ _ _ _ _ _ _ (ht y)] at hw
  exact hw

end WideJob
end

end BSV2.RAM.Main.Job
