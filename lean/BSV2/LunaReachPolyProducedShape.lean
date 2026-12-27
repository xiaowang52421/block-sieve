import BSV2.PolyTapeLayout
import BSV2.LunaReachPolyShapeSchedule

/-! Shape parameters for the complete multiplication plan. -/
namespace BSV2.Appendix.Product.Tape
open BSV2.Appendix.Gen.Emit ShortCost
variable {X : Type} {Γ : Gen.Emit.Frame X} {U i : X → ℕ} {l : ℕ}

theorem brief_active (h : Brief Γ U) : Brief Γ (fun x => active (U x)) :=
  (h.add ((Brief.const 1).sub h.num)).congr (fun _ => rfl)

theorem brief_bits_all (h : Brief Γ U) : Brief Γ (fun x => bits (U x)) :=
  (brief_bits (brief_active h) (fun _ => active_pos _)).congr (fun x => active_bits (U x))

theorem brief_lengthAt (hl : l=2 ∨ l=3) (h : Brief Γ U) (hi : Brief Γ i) :
    Brief Γ (fun x => lengthAt l (U x) (i x)) :=
  brief_size hl (brief_active h) (fun _ => active_pos _) hi

theorem lengthAt_pos (hl : l=2 ∨ l=3) (U i : ℕ) : 0 < lengthAt l U i :=
  (size_bound hl (active_pos U) i).1

theorem brief_segment (h : Brief Γ U) : Brief Γ (fun x => segment (U x)) :=
  ((brief_bits_all h).add (.const 2)).congr (fun _ => rfl)

private theorem brief_pow (h : Brief Γ U) (k : ℕ) : Brief Γ (fun x => U x ^ k) := by
  induction k with
  | zero => exact (Brief.const 1).congr (fun _ => by simp)
  | succ k ih => exact (ih.mul h).congr (fun x => (pow_succ (U x) k).symm)

theorem brief_width (h : Brief Γ U) : Brief Γ (fun x => width (U x)) := by
  have hb := brief_bits_all h
  exact ((Brief.const 2).mul (((Brief.const (2^32*1)).mul h).mul (brief_pow hb 32))).congr
    (fun _ => rfl)

theorem brief_depth (h : Brief Γ U) : Brief Γ (fun x => depth (U x)) := by
  have hb := brief_bits_all h
  exact (hb.mul (hb.add (.const 2))).congr (fun _ => rfl)

end BSV2.Appendix.Product.Tape
