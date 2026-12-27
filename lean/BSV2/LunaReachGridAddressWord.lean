import BSV2.GridRunCoordinates
import BSV2.LunaReachGridAddressLayout

/-! The packed address of any legal entry in an initialized plate is
strictly below the scratch region. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem wordAddress_lt_slotEnd (z : WideJob p d b) (k : ℕ)
    (i : Fin z.val.P.r) (o : Site z) :
    wordAddress z k i o < slotAt z k + extent z := by
  have ho : (code z o.1).val * rankAt z + o.2.val < points z * rankAt z := by
    calc
      _ < ((code z o.1).val+1)*rankAt z := by
        rw [Nat.add_mul,one_mul]
        have h := o.2.isLt
        omega
      _ ≤ _ := Nat.mul_le_mul_right _ (code z o.1).isLt
  have hi : (blockIndex z i).val * (points z * rankAt z) +
      ((code z o.1).val * rankAt z + o.2.val) < extent z := by
    calc
      _ < (blockIndex z i).val * (points z * rankAt z) + (points z * rankAt z) :=
        Nat.add_lt_add_left ho _
      _ = ((blockIndex z i).val+1) * (points z * rankAt z) := by
        rw [Nat.add_mul,one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (blockIndex z i).isLt
  unfold wordAddress
  simpa only [Nat.add_assoc] using (Nat.add_lt_add_left hi (slotAt z k))

theorem wordAddress_lt_tempAt (z : WideJob p d b) {k : ℕ} (hk : k < 8)
    (i : Fin z.val.P.r) (o : Site z) : wordAddress z k i o < tempAt z :=
  (wordAddress_lt_slotEnd z k i o).trans_le
    ((slotAt_before_flags z hk).trans (flagsAt_le_tempAt z))

theorem input_wordAddress_lt_tempAt (z : WideJob p d b)
    (i : Fin z.val.P.r) (o : Site z) : wordAddress z 0 i o < tempAt z :=
  wordAddress_lt_tempAt z (by decide) i o

theorem wordAddress_lt_wordSize (z : WideJob p d b) {c k : ℕ} (hk : k < 8)
    (ht : tempAt z < wordSize z.val.n c) (i : Fin z.val.P.r) (o : Site z) :
    wordAddress z k i o < wordSize z.val.n c :=
  (wordAddress_lt_tempAt z hk i o).trans ht

end
end BSV2.RAM.GridRun.Job.WideJob
