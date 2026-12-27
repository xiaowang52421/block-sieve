import BSV2.RAMFrontBuild
import BSV2.LunaSpaceLayout
import BSV2.RAMExitSpace

/-! The direction data and all frontier rows remain resident during a plate-slot update. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Finset
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]
variable {z : WideJob p d b} {rev : Bool} {j k : ℕ} {m w : Mem}

structure ResidentRows (z : WideJob p d b) (rev : Bool) (j : ℕ) (m : Mem) : Prop where
  prior : Prior z m
  flags : FlagRows z rev j (flagsAt z) (2 * clockAt z) m

theorem ResidentRows.advance (h : ResidentRows z rev j m) (hk : k < 8)
    (step : Commit (tempAt z) (slotAt z k) (extent z) m w) : ResidentRows z rev j w := by
  have hs := slotAt_before_flags z hk
  have ht : slotAt z k ≤ tempAt z :=
    (Nat.le_add_right ..).trans (hs.trans (flagsAt_le_tempAt z))
  obtain ⟨n,hn⟩ := step.stay ht
  have hp := Above.of_keeps hn (baseAt_le_slotAt z k)
  refine ⟨h.prior.advance hp le_rfl,?_⟩
  intro i hi
  exact flags_commit (h.flags i hi) (flagRow_before_temp z hi)
    (.inr (hs.trans (show flagsAt z ≤ flagRow z (flagsAt z) i from Nat.le_add_right ..))) step

end
end BSV2.RAM.Main.Job.WideJob
