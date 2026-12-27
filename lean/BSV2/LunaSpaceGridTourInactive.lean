import BSV2.LunaSpaceGridTourSetup

/-! Rejected scales perform no writes and contribute zero. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem step_none (z : WideJob p d b) (v : Request) (β i : ℕ)
    (adj : Bool) (D : Plate z) (h : i ∉ validScales (axes z) (ell z.val.n) β) :
    stepValue z v β adj D i = 0 := ite_eq_right h

variable {X : Type} {Γ : Frame X} {m L s l : X → ℕ}

theorem marker_test
    (hk : Frozen Γ (fun x => scaleWeight (m x) (L x) (s x) (l x))) :
    Test Γ (fun x => l x ∈ validScales (m x) (L x) (s x)) :=
  ((Quick.const 0).less hk.num).congr fun _ => positive_marker ..

end
end BSV2.RAM.GridRun.Job.WideJob
