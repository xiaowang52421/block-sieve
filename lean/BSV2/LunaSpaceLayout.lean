import BSV2.LunaSpaceSlots

/-! Bounds and live address calculations for the plate and frontier buffers. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}

theorem slotAt_zero (z : WideJob p d b) : slotAt z 0 = baseAt z := by
  simp [slotAt]

theorem slotAt_succ (z : WideJob p d b) (a : ℕ) :
    slotAt z (a+1) = slotAt z a + extent z := by
  simp [slotAt,Nat.add_mul,Nat.add_assoc]

theorem slotAt_le (z : WideJob p d b) {a c : ℕ} (h : a ≤ c) :
    slotAt z a ≤ slotAt z c :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem baseAt_le_slotAt (z : WideJob p d b) (a : ℕ) : baseAt z ≤ slotAt z a :=
  Nat.le_add_right ..

theorem slotAt_separate (z : WideJob p d b) {a c : ℕ} (h : a ≠ c) :
    Separate (slotAt z a) (extent z) (slotAt z c) (extent z) := by
  rcases lt_or_gt_of_ne h with h|h
  · exact .inl ((slotAt_succ z a).symm.le.trans (slotAt_le z (Nat.succ_le_iff.mpr h)))
  · exact .inr ((slotAt_succ z c).symm.le.trans (slotAt_le z (Nat.succ_le_iff.mpr h)))

theorem slotAt_before_flags (z : WideJob p d b) {a : ℕ} (h : a < 8) :
    slotAt z a + extent z ≤ flagsAt z :=
  (slotAt_succ z a).symm.le.trans (slotAt_le z (Nat.succ_le_iff.mpr h))

theorem flagsAt_le_tempAt (z : WideJob p d b) : flagsAt z ≤ tempAt z :=
  Nat.le_add_right ..

theorem flagRow_before_temp (z : WideJob p d b) {i : ℕ} (h : i ≤ 2 * clockAt z) :
    flagRow z (flagsAt z) i + points z ≤ tempAt z := by
  rw [← flagRow_next]
  exact flagRow_le z (flagsAt z) (Nat.succ_le_succ h)

theorem safe_slotAt (z : WideJob p d b) (a : ℕ) :
    safe z (tableAt z) (slotAt z a) := by
  refine ⟨le_rfl,?_⟩
  calc
    tableAt z + (z.val.P.N + points z) ≤ baseAt z := by
      rw [number]
      unfold baseAt countAt
      omega
    _ ≤ slotAt z a := baseAt_le_slotAt z a

theorem slotAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) (a : ℕ) :
    Frozen Γ (fun y => slotAt (u y) a) :=
  (origin.scope t).add ((Frozen.const a).mul (plate_size (u:=u) t))

theorem flagsAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => flagsAt (u y)) :=
  slotAt_frozen t 8

theorem tempAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => tempAt (u y)) :=
  flagRow_frozen (u:=u) t (flagsAt_frozen t)
    ((((Frozen.const 2).mul (clock_frozen.scope t))).add (.const 1))

end
end BSV2.RAM.Main.Job.WideJob

