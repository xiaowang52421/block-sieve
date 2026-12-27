import BSV2.RAMSheetCompile

/-! Table formation, including all point and inverse generation, is paid once out of the setup allowance for any fixed power saving. -/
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
variable [Fact (1<p^(d+1))]

variable {q : X → Request} {s l loc : X → ℕ}

theorem rows_charge {N t K : ℕ} (hp : 1≤N) (ht : t ≤ K) (hk : 1≤K) (L : ℕ) :
    (N*t+1)*L ≤ 3*(N*(K*L)) := by
  have h := Nat.mul_le_mul hp hk
  have b := Nat.mul_le_mul_left N ht
  rw [← Nat.mul_assoc N,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem compile_sheet (h : ℕ) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ha : Quick Γ loc) (hl : Frozen Γ l) (hs : Frozen Γ s)
    (bs : ∀ y, s y≤H (u y).val.n)
    (ht : ∀ y, (q y).ref<clockAt (u y))
    (spec : ∀ y, AtScale (u y) (q y) (s y) (l y)) :
    Work Γ (fun y => (u y).val.cold h) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ (spec y).Stored (loc y) w) := by
  let D := surveyOf (u:=u) t e ha hl hs bs ht spec
  obtain ⟨k,hk⟩ := survey_work t ha D
  obtain ⟨j,hj⟩ := D.span.small
  apply charge_setup (f:=fun y => (u y).val) h (j+k)
    (hk.post fun y _ hw => ⟨⟨_,hw.1⟩,hw.2⟩)
  intro y
  rw [pow_add]
  exact rows_charge ((Nat.pow_pos (by decide : 0<2)).trans_le (u y).property)
    (hj y) (Nat.pow_pos (Nat.pow_pos (by decide : 0<2))) _

end WideJob
end

end BSV2.RAM.Main.Job
