import BSV2.LunaReachGridInstall
import BSV2.GridRunSpans

/-! The eight plate slots are followed by contiguous frontier rows and a
scratch region. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary Appendix.Gen.Emit BSV2.RAM
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}

def flagRow (z : WideJob p d b) (base i : ℕ) := base + i * points z
def slotAt (z : WideJob p d b) (i : ℕ) := baseAt z + i * extent z
def flagsAt (z : WideJob p d b) := slotAt z 8
def tempAt (z : WideJob p d b) := flagRow z (flagsAt z) (2 * clockAt z + 1)

theorem flagRow_zero (z : WideJob p d b) (base : ℕ) : flagRow z base 0 = base := by
  simp [flagRow]

theorem flagRow_next (z : WideJob p d b) (base i : ℕ) :
    flagRow z base (i+1) = flagRow z base i + points z := by
  simp [flagRow,Nat.add_mul,Nat.add_assoc]

theorem flagRow_le (z : WideJob p d b) (base : ℕ) {i k : ℕ} (h : i ≤ k) :
    flagRow z base i ≤ flagRow z base k :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem slotAt_zero (z : WideJob p d b) : slotAt z 0 = baseAt z := by simp [slotAt]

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

theorem flagRow_frozen (t : Live (frame p d b) Γ (fun y => (u y).val))
    {base i : X → ℕ} (hb : Frozen Γ base) (hi : Frozen Γ i) :
    Frozen Γ (fun y => flagRow (u y) (base y) (i y)) :=
  hb.add (hi.mul ((point_count (u:=u) t)))

theorem extent_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => extent (u y)) :=
  ((shape b).lines.scope t).mul (((point_count (u:=u) t)).mul ((shape b).rank.scope t))

theorem slotAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) (a : ℕ) :
    Frozen Γ (fun y => slotAt (u y) a) :=
  (origin.scope t).add ((Frozen.const a).mul (extent_frozen t))

theorem flagsAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => flagsAt (u y)) := slotAt_frozen t 8

theorem tempAt_frozen (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    Frozen Γ (fun y => tempAt (u y)) :=
  flagRow_frozen t (flagsAt_frozen t) ((((Frozen.const 2).mul
    ((clock_frozen b).scope t))).add (.const 1))

end
end BSV2.RAM.GridRun.Job.WideJob

