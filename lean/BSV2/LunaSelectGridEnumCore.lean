import BSV2.LunaSelectGridCount
import BSV2.LunaSelectGridAnswer

/-! A normal-edge enumeration exposes the test, destination and coefficient
   generators on every live extension of the current frame. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.SparseCount
open scoped Classical
variable {p d : ℕ} {b : Family p d}
  {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {u : X → WideJob p d b} {s : X → ℕ}
noncomputable section

def moved (z : WideJob p d b) (P : AxisPlan z) (β : ℕ) (a : Fin (points z))
    (w : Fin (moveCount z β)) : AddressAt z :=
  next P ((code z).symm a) (codeDecode w)

def visits (z : WideJob p d b) (P : AxisPlan z) (β : ℕ) (a : Fin (points z))
    (w : Fin (moveCount z β)) : Prop := codeDecode w ∈ choices P β ((code z).symm a)

def Generated (Γ : Frame X) (u : X → WideJob p d b) (a : X → ℕ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f → ∀ ⦃r : Y → ℕ⦄,
    Quick Δ r → ∃ k : ℕ, Work Δ (fun y => RAM.limit (u (f y)).val.n^k)
      (fun y w => Above (r y) (Δ.mem y) w ∧ w (r y) = a (f y))

namespace Generated
theorem scope {a : X → ℕ} (h : Generated Γ u a) (t : Live Γ Δ f) :
    Generated Δ (fun y => u (f y)) (fun y => a (f y)) :=
  fun _ _ _ v _ hr => h (t.trans v) hr

theorem of_calc {a : X → ℕ} (t : Live (frame p d b) Γ (fun y => (u y).val))
    (compute : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄ (v : Live Γ Δ f)
      ⦃r : Y → ℕ⦄ (hr : Quick Δ r),
      Calc (((warm p d b).view (t.trans v)).openAt hr.wide) (fun y => a (f y))) :
    Generated Γ u a := by
  intro Y Δ f v r hr
  obtain ⟨k,q⟩ := ((warm p d b).view (t.trans v)).execute hr (Strip.one (compute v hr)).output
  exact ⟨k,q.post fun _ _ h => ⟨⟨_,h.1⟩,h.2⟩⟩
end Generated

def Entries (Γ : Frame X) (u : X → WideJob p d b) (M : ∀ i, MapAt (u i))
    (x y : ∀ i, AddressAt (u i)) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ j k : ∀ i, Fin (rankAt (u (f i))), Frozen Δ (fun i => (j i).val) →
    Frozen Δ (fun i => (k i).val) →
    Generated Δ (fun i => u (f i))
      (fun i => (M (f i) (y (f i),j i) (x (f i),k i)).val)

structure Enumeration (Γ : Frame X) (u : X → WideJob p d b) (P : ∀ i, AxisPlan (u i))
    (M : ∀ i, MapAt (u i)) (s : X → ℕ) : Prop where
  count : Frozen Γ (fun i => moveCount (u i) (s i))
  test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ i, Fin (points (u (f i)))) (w : ∀ i, Fin (moveCount (u (f i)) (s (f i)))),
    Frozen Δ (fun i => (a i).val) → Frozen Δ (fun i => (w i).val) →
    Generated Δ (fun i => u (f i)) (fun i => Appendix.Gen.bit (visits (u (f i)) (P (f i)) (s (f i)) (a i) (w i)))
  dest : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ i, Fin (points (u (f i)))) (w : ∀ i, Fin (moveCount (u (f i)) (s (f i)))),
    Frozen Δ (fun i => (a i).val) → Frozen Δ (fun i => (w i).val) →
    (∀ i, visits (u (f i)) (P (f i)) (s (f i)) (a i) (w i)) →
    Generated Δ (fun i => u (f i)) (fun i =>
      (code (u (f i)) (moved (u (f i)) (P (f i)) (s (f i)) (a i) (w i))).val)
  matrix : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ i, Fin (points (u (f i)))) (w : ∀ i, Fin (moveCount (u (f i)) (s (f i)))),
    Frozen Δ (fun i => (a i).val) → Frozen Δ (fun i => (w i).val) →
    (∀ i, visits (u (f i)) (P (f i)) (s (f i)) (a i) (w i)) →
    Entries Δ (fun i => u (f i)) (fun i => M (f i))
      (fun i => (code (u (f i))).symm (a i))
      (fun i => moved (u (f i)) (P (f i)) (s (f i)) (a i) (w i))

theorem Enumeration.scope {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
    (A : Enumeration Γ u P M s) (t : Live Γ Δ f) :
    Enumeration Δ (fun i => u (f i)) (fun i => P (f i)) (fun i => M (f i)) (fun i => s (f i)) :=
  ⟨A.count.scope t,fun _ _ _ v => A.test (t.trans v),fun _ _ _ v => A.dest (t.trans v),
    fun _ _ _ v => A.matrix (t.trans v)⟩

end
end BSV2.RAM.GridRun.Job.WideJob
