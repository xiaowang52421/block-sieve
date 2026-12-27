import BSV2.LunaScaleGridBind

/-! A generated decision guards the updates, including the cost of rejection. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {dst loc R : X → ℕ} {B : ∀ y, Plate (u y)}
theorem bit_fits (Γ : Frame X) (P : X → Prop) :
    Wide Γ (fun i => Appendix.Gen.bit (P i)) := by
  refine (Quick.const 1).wide.mono ?_
  intro i
  by_cases h : P i <;> simp [h]

variable [hp : Fact p.Prime]
theorem scalar_fits (Γ : Frame X) (c : X → ZMod (p^(d+1))) :
    Wide Γ (fun i => (c i).val) := by
  have : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (Quick.const (p^(d+1))).wide.mono fun _ => (ZMod.val_lt _).le

omit hp in
theorem Accrues.detect {P : X → Prop} [DecidablePred P]
    (gen : Generated Γ u (fun i => Appendix.Gen.bit (P i)))
    (hl : Frozen Γ loc) (hd : ∀ y, dst y + extent (u y) ≤ loc y)
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      (∀ y, P (f y)) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => B (f y))) :
    Accrues Γ u dst loc (fun y => if P y then R y else 0) (fun y => if P y then B y else 0) := by
  refine Accrues.bind gen hl hd (bit_fits Γ P) ?_
  intro Y Δ f t G read
  refine Accrues.guard (P:=fun i => P (f i)) (B:=fun i => B (f i)) (R:=fun i => R (f i))
    (fun _ _ _ v _ => read v) ?_
  intro Z Θ g v W ok
  exact next (t.trans v) (fun y => (G (g y)).trans (W y)) ok

end
end BSV2.RAM.GridRun.Job.WideJob

