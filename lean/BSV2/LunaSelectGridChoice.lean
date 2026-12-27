import BSV2.LunaSelectGridRound
import BSV2.LunaRateGridBranch
import BSV2.LunaEdgesGridCharge
import BSV2.LunaScaleWeights

/-! Compute the threshold and the sparse-branch test on the running frame. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {loc j : X → ℕ}

theorem compile_choice (k : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (_hj : Frozen Γ j) (_bound : ∀ y, j y < H (u y).val.n + 3) (ha : Quick Γ loc) :
    Work Γ (fun y => (u y).val.cold k) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = betaJ (u y) (j y) ∧
        w (loc y + 1) = Appendix.Gen.bit (sparseJ (u y) (j y))) := by
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) :=
    (L.read ha.wide ((Job.WideJob.scale_reg b).scope t)).calc
  have ch : Calc z (fun y => H (u y).val.n) :=
    (L.read ha.wide ((Job.WideJob.height_frozen b).scope t)).calc
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((Bound.identity (wideEnv p d b).toFrame.control).mono (fun x => limit_height x.val.n))
  have se : Short z.toFrame (fun y => ell (u y).val.n) :=
    (sh.add (.const 1)).mono fun y => ell_le_height _
  have cg : Calc z (fun y => heightJ (u y) (j y)) :=
    (L.read ha.wide ((Job.WideJob.smooth_reg b).scope t)).calc
  have cd : Calc z (fun y => 2*clockAt (u y)) :=
    (Calc.const 2).mul (L.read ha.wide ((Job.WideJob.clock_frozen b).scope t)).calc
  have cv : Calc z (fun y => divisor (2*clockAt (u y)) (ell (u y).val.n)) :=
    ((Calc.const 64).mul (cd.add (.const 1))).mul ce
  have cb : Calc z (fun y => betaJ (u y) (j y)) := cg.quot cv
    (fun y => divisor_pos _ (ell_pos _))
  have sb : Short z.toFrame (fun y => betaJ (u y) (j y)) :=
    sh.mono fun y => betaJ_le _ _
  have db : Detect z (fun y => 0 < betaJ (u y) (j y)) := (Calc.const 0).less cb
  have bitc : Calc z (fun y => Appendix.Gen.bit (sparseJ (u y) (j y))) := by
    apply db.cases
    · intro Y Δ f v hv
      have cr := Detect.sparseRootFits (cm.scope v) (ce.scope v) (cb.scope v)
        (v.short sm) (v.short se) hv
      have c := ((ch.scope v).less ((cg.scope v).pow 2)).and cr
      unfold Detect at c
      exact c.congr fun y => by simp [Appendix.Gen.bit, sparseJ, hv y]
    · intro Y Δ f v hv
      exact (Calc.const 0).congr fun y => by simp [Appendix.Gen.bit, sparseJ, hv y]
  obtain ⟨m,q⟩ := L.execute ha ((Strip.one cb).append (Strip.one bitc)).output
  refine charge_setup (f:=fun y => (u y).val) k m
    (q.post fun _ _ h => ⟨⟨_,h.1⟩,h.2.1,h.2.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

end
end BSV2.RAM.GridRun.Job.WideJob
