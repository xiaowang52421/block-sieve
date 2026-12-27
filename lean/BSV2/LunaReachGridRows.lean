import BSV2.LunaReachGridFrontier
import BSV2.LunaReachGridLayout
import BSV2.GridRunPrior

/-! Earlier frontier rows and the direction tables survive each separate
bitmap or plate update. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit BSV2.RAM Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {rev : Bool} {j base i k : ℕ} {m w : Mem}


private theorem flags_after_commit {S : Finset (AddressAt z)} {addr loc dst len : ℕ}
    (h : Flags m addr (S.map (code z).toEmbedding)) (ha : addr+points z ≤ loc)
    (hd : Separate addr (points z) dst len) (hc : Commit loc dst len m w) :
    Flags w addr (S.map (code z).toEmbedding) := by
  intro i
  refine (hc.read ((Nat.add_lt_add_left i.isLt addr).trans_le ha) ?_).trans (h i)
  have hi : i.val < points z := i.isLt
  unfold Separate at hd
  omega

def FlagRows (z : WideJob p d b) (rev : Bool) (j base i : ℕ) (w : Mem) :=
  ∀ k ≤ i, Flags w (flagRow z base k) ((frontier z rev j k).map (code z).toEmbedding)

theorem FlagRows.next (h : FlagRows z rev j base i m)
    (step : Commit (flagRow z base (i+2)) (flagRow z base (i+1)) (points z) m w ∧
      Flags w (flagRow z base (i+1)) ((frontier z rev j (i+1)).map (code z).toEmbedding)) :
    FlagRows z rev j base (i+1) w := by
  intro k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | lt
  · exact step.2
  have hs : flagRow z base k + points z ≤ flagRow z base (i+1) :=
    (flagRow_next z base k).symm.le.trans (flagRow_le z base lt)
  exact flags_after_commit (h k (Nat.le_of_lt_succ lt))
    (hs.trans (flagRow_le z base (by omega))) (.inl hs) step.1

structure ResidentRows (z : WideJob p d b) (rev : Bool) (j : ℕ) (m : Mem) : Prop where
  prior : Prior z m
  flags : FlagRows z rev j (flagsAt z) (2 * clockAt z) m

theorem ResidentRows.advance (h : ResidentRows z rev j m) (hk : k < 8)
    (step : Commit (tempAt z) (slotAt z k) (extent z) m w) : ResidentRows z rev j w := by
  have hs := slotAt_before_flags z hk
  have ht : slotAt z k ≤ tempAt z :=
    (Nat.le_add_right ..).trans (hs.trans (flagsAt_le_tempAt z))
  have hp := (step.stay ht).lower (baseAt_le_slotAt z k)
  refine ⟨h.prior.advance hp le_rfl,?_⟩
  intro i hi
  exact flags_after_commit (h.flags i hi) (flagRow_before_temp z hi)
    (.inr (hs.trans (show flagsAt z ≤ flagRow z (flagsAt z) i from Nat.le_add_right ..))) step

end
end BSV2.RAM.GridRun.Job.WideJob


