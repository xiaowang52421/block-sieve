import BSV2.LunaReachGridMarkUnion

/-! Initialize the bitmap by writing zero to every address. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {dst loc : X → ℕ}

theorem clearFlags (hd : Frozen Γ dst) (hn : Frozen Γ (fun y => points (u y))) :
    Work Γ (fun y => points (u y)) (fun y w =>
      MarkingSet (u y) (dst y) (loc y) ∅ (Γ.mem y) w) := by
  refine (Work.array (F:=fun _ _ => 0) hd hn.num
    (fun _ _ _ _ _ _ _ _ => .const 0)).post ?_
  intro y w hw
  refine ⟨⟨Γ.mem y,⟨0,Keeps.refl _ _ _⟩,hw.1⟩,?_⟩
  intro i
  simpa using hw.2 i.val i.isLt

end
end BSV2.RAM.GridRun.Job.WideJob


