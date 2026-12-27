import BSV2.LunaReachGridTrail

/-! Probe every address, scanning candidates only at marked addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {addr dst loc s : X → ℕ}
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
variable {a : ∀ i, Fin (points (u i))} {U : ∀ y, Finset (AddressAt (u y))}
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


end
end BSV2.RAM.GridRun.Job.WideJob

