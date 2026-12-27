import BSV2.LunaReachGridInstall
import BSV2.LunaReachGridThin
import BSV2.RAMBatchBitmap

/-! The installed input mask is the physical bitmap of the initial support. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem Installed.flags_start {z : WideJob p d b} {rev : Bool} {j : ℕ} {m w : Mem}
    (q : Installed z rev j m w) : Flags w 0 ((startSet z rev j).map (code z).toEmbedding) :=
  q.flags

end
end BSV2.RAM.GridRun.Job.WideJob
