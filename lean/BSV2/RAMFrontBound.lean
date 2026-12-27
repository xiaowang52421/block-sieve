import BSV2.RAMFrontBuild

/-! Charge the entire prefix bitmap program, including the original permutation, against the common unit times the clock length. -/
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

theorem rowFee_le_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ {p d b : ℕ} [Fact p.Prime] [Fact (1<p^(d+1))]
      (F : Provider (p^(d+1))) (z : WideJob p d b), z.val.n = n →
      ∀ (rev : Bool) (j : ℕ), F.alpha z.val.n ≤ 1 → sparseJ z j →
        ((points z + rowFee F z rev j : ℕ) : ℝ) ≤ (ell z.val.n : ℝ)^5 * (9*layerUnit F z j) := by
  filter_upwards [allowanceAt_le_eventually,
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000)] with n h he
  intro p d b hp hp' F z hz rev j ha hs
  subst n
  have hv := h F z rfl rev j ha hs
  have hz : 0 < (ratePlans z).length := by
    rw [ratePlans_length]
    unfold clockAt tickCount
    positivity
  have hx : points z ≤ allowanceAt F z rev j 0 + 1 :=
    (Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_succ _))
  have hpnt : (points z:ℝ) ≤ 9*layerUnit F z j := by
    have e := Nat.cast_le (α:=ℝ) |>.mpr hx
    rw [Nat.cast_add,Nat.cast_one] at e
    exact e.trans (hv _ hz)
  have hsum : (rowFee F z rev j:ℝ) ≤ ((ratePlans z).length:ℝ)*(9*layerUnit F z j) := by
    unfold rowFee
    rw [← ratePlans_length_program,Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ range (ratePlans z).length, (9*layerUnit F z j) := by
        refine sum_le_sum fun i hi => ?_
        rw [Nat.cast_add,Nat.cast_one]
        exact hv i (mem_range.mp hi)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [Nat.cast_add]
  refine (add_le_add hpnt hsum).trans ?_
  rw [← one_add_mul,ratePlans_length]
  apply mul_le_mul_of_nonneg_right
  · rw [add_comm]
    exact_mod_cast clockAt_power z he
  exact (Nat.cast_nonneg _).trans hpnt

end WideJob
end

end BSV2.RAM.Main.Job
