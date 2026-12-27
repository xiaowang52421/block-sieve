import BSV2.RAMEmitCompile
import BSV2.LunaRateScanFee

/-! Convert an eventually absorbed preparatory factor to ordinary work. A single fixed time multiplier covers all smaller inputs. -/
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

open Filter Supply

theorem absorb_dispatch {Q : X → Mem → Prop}
    (h : Scaled Γ (fun i => limit (u i).val.n) R Q)
    (ho : ∀ i, R i ≤ S i)
    (he : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i, (u i).val.n = n →
      (R i+1)*limit n^k ≤ S i) :
    Work Γ S Q := by
  obtain ⟨k,h⟩ := h
  obtain ⟨B,hB⟩ := eventually_atTop.1 (he k)
  apply h.cost (.const (B^k+2))
  intro i
  by_cases hlarge : B ≤ (u i).val.n
  · have H := hB _ hlarge i rfl
    exact (Nat.succ_le_succ H).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have small := (limit_small (u i).val.n).trans ((u i).val.toCase.pad_le.trans
    ((u i).val.size_le.trans (not_le.mp hlarge).le))
  have e := Nat.mul_le_mul (Nat.succ_le_succ (ho i)) (Nat.pow_le_pow_left small k)
  rw [Nat.mul_add (S i+1) (B^k)]
  exact Nat.add_le_add e (Nat.mul_pos (Nat.succ_pos _) (by decide))

end WideJob
end

end BSV2.RAM.Main.Job
