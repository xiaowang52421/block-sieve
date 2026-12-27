import BSV2.RAMFrontBuild
import BSV2.RAMWarmPositions

/-! Fixed plate slots, followed by frontier flags and temporary storage. -/
namespace BSV2.RAM.Main.Job.WideJob
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]

def slotAt (z : WideJob p d b) (t : ℕ) := baseAt z + t * extent z
def flagsAt (z : WideJob p d b) := slotAt z 8
def tempAt (z : WideJob p d b) := flagRow z (flagsAt z) (2 * clockAt z + 1)

end
end BSV2.RAM.Main.Job.WideJob

