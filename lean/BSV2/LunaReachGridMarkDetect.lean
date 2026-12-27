import BSV2.LunaReachGridMarkBind
import BSV2.LunaReachGridMarkGuard

/-! Evaluate a generated decision bit and visit the marked branch only when it is true. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc R : X → ℕ} {S : ∀ y, Finset (AddressAt (u y))}

theorem mark_bit_fits (Γ : Frame X) (P : X → Prop) [DecidablePred P] :
    Wide Γ (fun i => Appendix.Gen.bit (P i)) := by
  refine (Quick.const 1).wide.mono ?_
  intro i
  by_cases h : P i <;> simp [h]
theorem MarksSet.detect {P : X → Prop} [DecidablePred P]
    (gen : Generated Γ u (fun y => Appendix.Gen.bit (P y)))
    (hl : Frozen Γ loc) (hd : ∀ y, dst y + points (u y) ≤ loc y)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (points (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      MarksSet Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => S (f y))) :
    MarksSet Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then S y else ∅) := by
  refine MarksSet.bind gen hl hd (mark_bit_fits Γ P) ?_
  intro Y Δ f t G read
  refine MarksSet.guard (P:=fun y => P (f y)) (S:=fun y => S (f y)) (R:=fun y => R (f y))
    (fun _ _ _ v _ => read v) ?_
  intro Z Θ g v W ok
  exact next (t.trans v) (fun y => (G (g y)).trans (W y)) ok

end
end BSV2.RAM.GridRun.Job.WideJob

