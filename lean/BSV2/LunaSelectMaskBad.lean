import BSV2.LunaReachTransition
import BSV2.LunaSelectApply
import BSV2.RAMExitRequest

/-! Mask a plate with the exceptional set of a selected section step. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Provider (p^(d+1))} {c : ℕ} {rev : Bool} {j ref : X → ℕ}
variable {C : ∀ y, Buffers (u y)} {D : ∀ y, Plate (u y)} {a k : ℕ}

theorem Stage.maskBad (L : Stage Γ u F c j) (rev : Bool) (ha : a < 8) (hk : k < 8)
    (ne : a ≠ k) (hr : Frozen Γ ref) (ht : ∀ y, ref y < clockAt (u y))
    (hd : ∀ y, C y a = some (D y)) :
    Transition Γ u rev j C
      (fun y => putAt (C y) k (maskPlate true
        (SparseCount.abnormal (oddStep (u y) (ref y) (ht y)).plan (betaJ (u y) (j y))) (D y)))
      (fun y => (u y).val.cold 4 + extent (u y)) := by
  refine Transition.put hk ?_
  intro Y Δ f t H
  have v := L.layer.live.trans t
  have e : Express Δ (fun y => projectRequest (u (f y)) (tempAt (u (f y))) 0 0
      (ref (f y)) false) :=
    project_request false v (tempAt_frozen v) (.const 0) (.const 0) (hr.scope t)
  have G y : Appendix.Product.Machine.Scale.Groups (code (u (f y))) (Δ.mem y)
      (slotAt (u (f y)) a) (D (f y)) := (H y).2 a ha _ (hd (f y))
  have bound (n : ℕ) (hn : n < 8) (y : Y) :
      slotAt (u (f y)) n + extent (u (f y)) ≤ tempAt (u (f y)) :=
    (slotAt_before_flags _ hn).trans (flagsAt_le_tempAt _)
  have h := apply_outliers true 4 v e (L.layer.beta.scope t)
    (slotAt_frozen v a) (slotAt_frozen v k) (tempAt_frozen v)
    (fun y => betaJ_le _ _) (fun y => ht (f y))
    (fun y => slotAt_separate (u (f y)) ne) (bound a ha) (bound k hk) G
  exact h.post fun y w hw => by
    rw [project_outliers _ _ _ _ _ _ _ (ht (f y))] at hw
    exact hw

end
end BSV2.RAM.Main.Job.WideJob
