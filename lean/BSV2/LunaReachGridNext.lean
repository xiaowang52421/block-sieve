import BSV2.LunaReachGridTrailRun
import BSV2.GridRunLayer

/-! A scan moves to the next resident row and leaves all earlier rows intact. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {base i j : X → ℕ} {rev : Bool}

def nextTrail (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hb : Frozen Γ base) (hi : Frozen Γ i)
    (h : ∀ y, FlagRows (u y) rev (j y) (base y) (i y) (Γ.mem y)) :
    Trail Γ u (fun y => flagRow (u y) (base y) (i y))
      (fun y => flagRow (u y) (base y) (i y+1)) (fun y => flagRow (u y) (base y) (i y+2))
      (fun y => frontier (u y) rev (j y) (i y)) := by
  refine ⟨t,⟨flagRow_frozen t hb hi,?_,?_,fun y => h y _ le_rfl⟩,
    flagRow_frozen t hb (hi.add (.const 1)),
    flagRow_frozen t hb (hi.add (.const 2)),?_⟩
  · intro y
    exact (flagRow_next _ _ _).symm.le.trans (flagRow_le _ _ (Nat.le_succ _))
  · exact fun _ => .inl (flagRow_next _ _ _).symm.le
  exact fun _ => (flagRow_next _ _ _).symm.le

theorem flagRow_above {z : WideJob p d b} {base i : ℕ} {m w : Mem}
    (step : Commit (flagRow z base (i+2)) (flagRow z base (i+1)) (points z) m w) :
    Above base m w := by
  obtain ⟨_,h⟩ := step.stay (flagRow_le z base (Nat.le_succ _))
  exact Above.of_keeps h (Nat.le_add_right ..)
variable {F : Kernel (p^(d+1))} [Fact (1<p^(d+1))]

theorem SparseLayer.nextRow (L : SparseLayer Γ u F j)
    (hb : Frozen Γ base) (hi : Frozen Γ i)
    (hil : ∀ y, i y < (sectionProgram (u y)).length)
    (h : ∀ y, FlagRows (u y) rev (j y) (base y) (i y) (Γ.mem y)) :
    Scaled Γ (fun y => limit (u y).val.n)
      (fun y => scanFee (u y) (betaJ (u y) (j y)) (frontier (u y) rev (j y) (i y)) 0)
      (fun y w => Above (base y) (Γ.mem y) w ∧ FlagRows (u y) rev (j y) (base y) (i y+1) w) := by
  let T := nextTrail L.live hb hi h
  refine (L.atIndex hi hil).dispatch ?_
  intro Y Δ f v N
  have T' := T.scope v.live (fun y => by rw [v.memory y]; exact Commit.refl _ _ _ _)
  refine (T'.run N).post ?_
  intro y w hw
  have hnext : Row.advance (sectionStep (u (f y)) (i (f y)) (hil (f y))).plan
      (betaJ (u (f y)) (j (f y))) (frontier (u (f y)) rev (j (f y)) (i (f y))) =
      frontier (u (f y)) rev (j (f y)) (i (f y)+1) :=
    (frontier_next _ _ _ _ _).symm
  change MarkingSet _ _ _ (Row.advance _ _ _) _ _ at hw
  rw [hnext] at hw
  have hr : FlagRows (u (f y)) rev (j (f y)) (base (f y)) (i (f y)) (Δ.mem y) := by
    rw [v.memory y]
    exact h (f y)
  have ha := flagRow_above hw.1
  rw [v.memory y] at ha
  exact ⟨ha,hr.next hw⟩

end
end BSV2.RAM.GridRun.Job.WideJob

