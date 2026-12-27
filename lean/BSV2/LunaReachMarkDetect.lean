import BSV2.LunaReachMarkBind
import BSV2.LunaReachMarkGuard
import BSV2.RAMEdgeTest

/-! Evaluate a generated decision bit and visit the marked branch only when it is true. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc R : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}

theorem MarksSet.detect {P : X → Prop} [DecidablePred P]
    (gen : Generated Γ u (fun y => Appendix.Gen.bit (P y)))
    (hl : Frozen Γ loc) (hd : ∀ y, dst y + points (u y) ≤ loc y)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => S (f y))) :
    MarksSet Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then S y else ∅) := by
  refine MarksSet.bind gen hl hd (bit_fits Γ P) ?_
  intro Y Δ f t G read
  refine MarksSet.guard (P:=fun y => P (f y)) (S:=fun y => S (f y)) (R:=fun y => R (f y))
    (fun _ _ _ v _ => read v) ?_
  intro Z Θ g v W ok
  exact next (t.trans v) (fun y => (G (g y)).trans (W y)) ok

end
end BSV2.RAM.Main.Job.WideJob
