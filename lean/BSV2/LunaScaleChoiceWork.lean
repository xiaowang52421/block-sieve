import BSV2.LunaScaleChoiceDefs

/-! Compile the threshold and sparse-branch decision for an actual layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
noncomputable section
variable {p d b : ℕ} [Fact p.Prime] {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {loc j : X → ℕ}

theorem compile_choice (k : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hj : Frozen Γ j) (_bound : ∀ y, j y < H (u y).val.n + 3) (ha : Quick Γ loc) :
    Work Γ (fun y => (u y).val.cold k) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ w (loc y) = betaJ (u y) (j y) ∧
        w (loc y + 1) = Appendix.Gen.bit (sparseJ (u y) (j y))) := by
  classical
  let L := (warm p d b).view t
  let z := L.openAt ha.wide
  let e := liftTo (u:=u) t ha.wide
  have cm : Calc z (fun y => axes (u y)) := (engine p d b).atlas.count.scope e
  have sm : Short z.toFrame (fun y => axes (u y)) := e.short (engine p d b).atlas.short
  have ce : Calc z (fun y => ell (u y).val.n) := (settings (p:=p) (d:=d) (b:=b)).ell.scope e
  have ch : Calc z (fun y => H (u y).val.n) :=
    (height_calc (p:=p) (d:=d) (b:=b)).scope ((widen p d b).trans e)
  have sh : Short z.toFrame (fun y => H (u y).val.n) :=
    e.short ((widen p d b).short (height_short (p:=p) (d:=d) (b:=b)))
  have se : Short z.toFrame (fun y => ell (u y).val.n) :=
    (sh.add (.const 1)).mono fun y => ell_le_height _
  have cp : Calc z (fun y => points (u y)) := (L.read ha.wide (point_count t)).calc
  have cl := cp.log2Bound ch sh (fun y => points_lt_height (u y))
  have cj : Calc z (fun y => j y) := (L.read ha.wide hj).calc
  have cg : Calc z (fun y => heightJ (u y) (j y)) := (cl.sub cj).sub (.const 2)
  have cd : Calc z (fun y => 2*clockAt (u y)) :=
    (Calc.const 2).mul (L.read ha.wide (clock_frozen.scope t)).calc
  have cv : Calc z (fun y => SparseCount.divisor (2*clockAt (u y)) (ell (u y).val.n)) :=
    ((Calc.const 64).mul (cd.add (.const 1))).mul ce
  have cb : Calc z (fun y => betaJ (u y) (j y)) :=
    cg.quot cv (fun y => SparseCount.divisor_pos _ (ell_pos _))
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
      exact c.congr fun y => by simp [Appendix.Gen.bit,sparseJ,hv y]
    · intro Y Δ f v hv
      exact (Calc.const 0).congr fun y => by simp [Appendix.Gen.bit,sparseJ,hv y]
  have T := (Strip.one cb).append (Strip.one bitc)
  obtain ⟨m,q⟩ := L.execute ha T.output
  refine charge_setup (f:=fun y => (u y).val) k m
    (q.post fun _ _ h => ⟨⟨_,h.1⟩,h.2.1,h.2.2⟩) ?_
  intro y
  exact (Nat.le_mul_of_pos_left _ (positive (u y))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))

end
end BSV2.RAM.Main.Job.WideJob
