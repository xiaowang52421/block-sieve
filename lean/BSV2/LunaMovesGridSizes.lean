import BSV2.LunaEdgesGridSheetRead
import BSV2.LunaSpaceGridPassLayout

/-! The coefficient bank endpoint is a readable function of the header. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
  {q : X → Request} {s loc : X → ℕ}

 theorem Sizes.fast_end (h : Sizes Γ u q s) (ha : Frozen Γ loc) :
    Frozen Γ (fun x => endBank (u x) (q x) (loc x)) := by
  have c : Frozen Γ (fun x => 2*samples (u x) (q x)) :=
    fun _ _ _ t => (Quick.const 2).mul (h.slots t)
  have k := (h.rank.mul (h.rank.mul h.rank)).mul c
  exact ((ha.add k).add k).add k

end
end BSV2.RAM.GridRun.Job.WideJob
