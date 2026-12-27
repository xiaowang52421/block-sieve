import BSV2.LunaSelectGridCountUse

/-! Run the sparse scan only in the branch selected by the computed threshold. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
  {u : X → WideJob p d b} {loc j R : X → ℕ} {P : X → Mem → Prop}

theorem choose_layers (k : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hj : Frozen Γ j) (bound : ∀ y, j y < H (u y).val.n+3) (ha : Frozen Γ loc)
    (yes : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, sparseJ (u (f y)) (j (f y))) →
      Frozen Δ (fun y => betaJ (u (f y)) (j (f y))) →
      Frozen Δ (fun y => moveCount (u (f y)) (betaJ (u (f y)) (j (f y)))) →
      Work Δ (fun y => R (f y)) (fun y => P (f y)))
    (no : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Above (loc (f y)) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, ¬ sparseJ (u (f y)) (j (f y))) →
      Work Δ (fun y => R (f y)) (fun y => P (f y))) :
    Work Γ (fun y => (u y).val.cold k + R y) P := by
  classical
  have run : Work Γ (fun y => (u y).val.cold k + ((u y).val.cold k + R y)) P := by
    refine (compile_choice k t hj bound ha.num).seq
      (S:=fun y => (u y).val.cold k + R y) ?_
    intro Y Δ f v hstate
    have hb : Wide Δ (fun y => betaJ (u (f y)) (j (f y))) := by
      have hh : Wide Δ (fun y => H (u (f y)).val.n) :=
        (Bound.identity Δ.words).mono fun y =>
          ((limit_height _).trans (u (f y)).val.size.room).trans_eq ((t.trans v).size y).symm
      exact hh.mono fun y => betaJ_le _ _
    have test : Test Δ (fun y => sparseJ (u (f y)) (j (f y))) :=
      (((ha.scope v).num.add (.const 1)).read (fun y => (hstate y).2.2)
        ((Bound.const 1).mono fun y => by unfold Appendix.Gen.bit; split <;> omega))
    have cb : Quick Δ (fun y => betaJ (u (f y)) (j (f y))) :=
      (ha.scope v).num.read (fun y => (hstate y).2.1) hb
    refine Work.branch (R:=fun y => (u (f y)).val.cold k + R (f y)) test ?_ ?_
    · intro Z Θ g w hs
      refine Work.bind (cb.scope w) ?_
      intro W Ω l a cb'
      let v' := (v.trans w.live).trans a.live
      have hab : ∀ z, Above (loc (f (g (l z)))) (Γ.mem (f (g (l z)))) (Ω.mem z) :=
        fun z => by rw [a.memory z,w.memory (l z)]; exact (hstate (g (l z))).1
      refine use_count (u:=fun z => u (f (g (l z)))) k (t.trans v')
        (ha.scope v') cb' (fun z => betaJ_le _ _)
        (v'.wide (moveCount_wide t (fun y => ell_mul_betaJ_le (u y) (j y)))) ?_
      intro V Ξ e d' hab' hb' hc'
      exact yes (v'.trans d') (fun z => (hab (e z)).trans (hab' z))
        (fun z => hs (l (e z))) hb' hc'
    · intro Z Θ g w hs
      have q := no (v.trans w.live)
        (fun z => by rw [w.memory z]; exact (hstate (g z)).1) hs
      exact q.mono fun z => Nat.le_add_left ..
  exact run.cost (.const 2) (fun y => by omega)

end
end BSV2.RAM.GridRun.Job.WideJob
