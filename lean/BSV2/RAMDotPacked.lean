import BSV2.RAMQuickPacked

/-! Constant-cost plane operations in the dynamic frame, with no loop over the packed lanes. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

namespace PackedQuery

theorem broadcast (hl : Quick Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (hr : Quick Γ (fun x => (r x).val)) : PackedQuery Γ (L:=L) (fun x _ => r x) :=
  (hl.broadcastVal hr hs).congr fun x => (uniform_rep (L x) (r x)).canonical

theorem binary (hl : Quick Γ L) (hs : Wide Γ (fun x => 2^(b*L x)))
    (g : ZMod b → ZMod b → ZMod b) (hv : PackedQuery Γ v) (hw : PackedQuery Γ w) :
    PackedQuery Γ (fun x j => g (v x j) (w x j)) := by
  obtain ⟨u,cu,hu⟩ := hv.emit
  obtain ⟨z,cz,hz⟩ := hw.emit
  have span := hl.twoPow (hs.mono fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (NeZero.pos b)))
  have cc (p : ZMod b × ZMod b) : Quick Γ (fun x => clause (L x) g p (u x) (z x)) := by
    have q := cu.shiftR ((Quick.const p.1.val).mul hl)
    have d := cz.shiftR ((Quick.const p.2.val).mul hl)
    have e := Quick.op .band q d (q.wide.mono fun _ => Nat.and_le_left)
    exact (e.rem span (fun _ => by positivity)).shiftL
      ((Quick.const (g p.1 p.2).val).mul hl)
      (hs.mono fun _ => (place_lt (ZMod.val_lt (g p.1 p.2)) _ _).le)
  have seq (ps : List (ZMod b × ZMod b)) :
      Quick Γ (fun x => combine (L x) g (u x) (z x) ps) := by
    induction ps with
    | nil => exact .const 0
    | cons p ps ih =>
      exact Quick.op .bor (cc p) ih (hs.mono fun _ => (combine_lt g _ _ _ (p::ps)).le)
  exact (seq (pairs b)).congr fun x => (combine_rep g (hu x) (hz x)).canonical

end PackedQuery

end BSV2.RAM
