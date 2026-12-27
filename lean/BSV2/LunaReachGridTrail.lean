import BSV2.LunaReachGridBitmapRows
import BSV2.LunaReachGridMarkCandidate
import BSV2.LunaReachGridMarkClear
import BSV2.LunaReachGridTargets
import BSV2.LunaRateGridScanFee

/-! The current bitmap and its disjoint destination survive a marked scan. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
variable {u : X → WideJob p d b} {addr dst loc s : X → ℕ}
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
variable {a : ∀ i, Fin (points (u i))} {U : ∀ y, Finset (AddressAt (u y))}
structure Trail (Γ : Frame X) (u : X → WideJob p d b) (addr dst loc : X → ℕ)
    (U : ∀ i, Finset (AddressAt (u i))) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  flags : Bitmap Γ u addr dst (fun i => points (u i)) loc U
  write : Frozen Γ dst
  temp : Frozen Γ loc
  hi : ∀ i, dst i + points (u i) ≤ loc i

def Trail.scope (T : Trail Γ u addr dst loc U) (t : Live Γ Δ g)
    (h : ∀ i, Commit (loc (g i)) (dst (g i)) (points (u (g i))) (Γ.mem (g i)) (Δ.mem i)) :
    Trail Δ (fun i => u (g i)) (fun i => addr (g i)) (fun i => dst (g i))
      (fun i => loc (g i)) (fun i => U (g i)) :=
  ⟨T.live.trans t,T.flags.scope t h,T.write.scope t,T.temp.scope t,fun _ => T.hi _⟩

theorem Trail.mark (T : Trail Γ u addr dst loc U) (N : Enumeration Γ u P M s)
    (ha : Frozen Γ (fun i => (a i).val)) :
    MarksSet Γ u dst loc (fun i => ∑ _ : Fin (moveCount (u i) (s i)), (0+1:ℕ))
      (fun i => arrivals (u i) (P i) (s i) (a i)) := by
  refine MarksSet.biUnion (u:=u) (U:=fun _ _ => 0)
    (K:=fun i => hit (u i) (P i) (s i) (a i)) N.count ?_
  intro Y Δ f t H w hw
  have L := T.scope t H
  exact MarksSet.candidate (a:=fun i => a (f i)) (w:=w) (N.scope t) L.live (ha.scope t)
    hw L.write L.temp L.hi


end
end BSV2.RAM.GridRun.Job.WideJob


