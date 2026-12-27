import BSV2.LunaReachGridAddressBound

/-! Addresses within the input, plate slots, and stored frontier rows all
lie below the scratch region. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d}

theorem slotAt_lt_tempAt (z : WideJob p d b) {k : ℕ} (hk : k < 8) :
    slotAt z k < tempAt z := by
  have h : 0 < (2 * clockAt z + 1) * points z :=
    Nat.mul_pos (by omega) (positive z)
  have hf : flagsAt z < tempAt z := by
    unfold tempAt flagRow
    omega
  exact ((Nat.le_add_right ..).trans (slotAt_before_flags z hk)).trans_lt hf

theorem slotAt_add_lt_tempAt (z : WideJob p d b) {k a : ℕ} (hk : k < 8)
    (ha : a < extent z) : slotAt z k + a < tempAt z :=
  (Nat.add_lt_add_left ha _).trans_le
    ((slotAt_before_flags z hk).trans (flagsAt_le_tempAt z))

theorem flagRow_add_lt_tempAt (z : WideJob p d b) {i a : ℕ}
    (hi : i ≤ 2 * clockAt z) (ha : a < points z) :
    flagRow z (flagsAt z) i + a < tempAt z :=
  (Nat.add_lt_add_left ha _).trans_le (flagRow_before_temp z hi)

theorem input_add_lt_tempAt (z : WideJob p d b) {a : ℕ} (ha : a < points z) :
    a < tempAt z := by
  have h : points z ≤ slotAt z 0 := (above z).trans
    ((Nat.le_succ _).trans (baseAt_le_slotAt z 0))
  exact ha.trans (h.trans_lt (slotAt_lt_tempAt z (by decide)))

theorem table_add_lt_tempAt (z : WideJob p d b) {a : ℕ}
    (ha : tableAt z + a ≤ countAt z) : tableAt z + a < tempAt z :=
  (ha.trans_lt (show countAt z < slotAt z 0 from
    (Nat.lt_succ_self _).trans_le (baseAt_le_slotAt z 0))).trans
      (slotAt_lt_tempAt z (by decide))

end
end BSV2.RAM.GridRun.Job.WideJob
