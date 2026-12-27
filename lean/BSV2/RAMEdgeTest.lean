import BSV2.RAMEdgeSpace

/-! Branch on the emitted decision bit, charging even a rejected candidate for the test. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

theorem bit_fits (Γ : Frame X) (P : X → Prop) :
    Wide Γ (fun i => Appendix.Gen.bit (P i)) := by
  refine (Quick.const 1).wide.mono ?_
  intro i
  by_cases h : P i <;> simp [h]

theorem scalar_fits (Γ : Frame X) (c : X → ZMod (p^(d+1))) :
    Wide Γ (fun i => (c i).val) := by
  have : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (Quick.const (p^(d+1))).wide.mono fun _ => (ZMod.val_lt _).le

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

end WideJob
end

end BSV2.RAM.Main.Job
