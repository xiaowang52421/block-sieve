import BSV2.LunaScaleGridSource
import BSV2.LunaRateGridScanFee

/-! Visit the address bitmap, then enumerate candidates only at marked addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {src dst loc addr s : X → ℕ}
variable {D : ∀ i, Plate (u i)} {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
variable {U : ∀ i, Finset (AddressAt (u i))}
def scanned (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) : Plate z :=
  ∑ a : Fin (points z), selectedBlock adj z P M β S D a

theorem EdgeSpace.scan [hp : Fact p.Prime] (E : EdgeSpace Γ u src dst loc D)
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

end
end BSV2.RAM.GridRun.Job.WideJob
