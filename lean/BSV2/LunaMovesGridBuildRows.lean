import BSV2.LunaReachGridAllowance

/-! Build every frontier row in order while retaining all lower addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {F : Kernel (p^(d+1))} {rev : Bool} {j base : X → ℕ}

theorem SparseLayer.buildRows (L : SparseLayer Γ u F j) (hb : Frozen Γ base)
    (init : ∀ y, FlagRows (u y) rev (j y) (base y) 0 (Γ.mem y)) :
    Work Γ (fun y => rowFee F (u y) rev (j y)) (fun y w =>
      Above (base y) (Γ.mem y) w ∧
      FlagRows (u y) rev (j y) (base y) (sectionProgram (u y)).length w) := by
  let I y n w := Above (base y) (Γ.mem y) w ∧ FlagRows (u y) rev (j y) (base y) n w
  refine Work.walk (I:=I) (U:=fun y => allowanceAt F (u y) rev (j y)) L.length.num
    (fun y => ⟨⟨0,Keeps.refl _ _ _⟩,init y⟩) ?_
  intro Y Δ f t i ci hi H
  refine ((L.scope t).nextRowWork (hb.scope t) ci hi (fun y => (H y).2)).post ?_
  intro y w hw
  exact ⟨(H y).1.trans hw.1,hw.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob
