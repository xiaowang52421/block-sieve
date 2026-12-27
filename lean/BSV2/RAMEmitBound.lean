import BSV2.RAMEmitFee

/-! The complete per-step allowance, including the ceiling and the explicit visits, is uniformly bounded by nine common layer units. -/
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

open Filter

theorem allowanceAt_le_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), F.alpha z.val.n ≤ 1 → sparseJ z j →
      ∀ i : ℕ, i < (ratePlans z).length →
        (allowanceAt F z rev j i : ℝ)+1 ≤ 9*layerUnit F z j := by
  filter_upwards [scanFee_layerUnit_eventually 0,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n h he
  intro p d b hp F z hz rev j ha hs i hi
  subst n
  have hv := h F z rfl rev j ha hs i hi
  rw [pow_zero,mul_one,Nat.cast_add,Nat.cast_one] at hv
  have h1 := layerUnit_one F z j he ha
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*layerUnit F z j by linarith only [h1])
  unfold allowanceAt visitsAt frontier
  rw [Nat.cast_add]
  linarith only [hv,h1,hc]

end WideJob
end

end BSV2.RAM.Main.Job
