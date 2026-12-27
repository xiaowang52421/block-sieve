import BSV2.RAMEdgeTest

/-! Iterating over all local coordinates costs only a fixed power of the word limit per candidate. -/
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

theorem rank_fee (z : WideJob p d b) (r : ℕ) :
    (∑ _ : Fin (rankAt z), (r+1)) + 1 ≤ 2*((r+1)*limit z.val.n^14) := by
  have h := rankAt_sq_bound z
  have hr : rankAt z ≤ limit z.val.n^14 :=
    (show rankAt z ≤ (rankAt z)^2 from Nat.le_self_pow (by decide) _).trans h
  have hp : 0 < (r+1)*limit z.val.n^14 :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.pow_pos (by decide)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm (rankAt z)]
  have := Nat.mul_le_mul_left (r+1) hr
  omega

theorem Accrues.rankSum {K : ∀ i, Fin (rankAt (u i)) → Plate (u i)}
    (t : Live (frame p d b) Γ (fun i => (u i).val))
    (next : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
      (∀ y, Commit (loc (f y)) (dst (f y)) (extent (u (f y))) (Γ.mem (f y)) (Δ.mem y)) →
      ∀ j : ∀ y, Fin (rankAt (u (f y))), Frozen Δ (fun y => (j y).val) →
      Accrues Δ (fun y => u (f y)) (fun y => dst (f y)) (fun y => loc (f y))
        (fun y => R (f y)) (fun y => K (f y) (j y))) :
    Accrues Γ u dst loc R (fun i => ∑ j, K i j) :=
  (Accrues.sum (u:=u) (K:=K) (U:=fun i _ => R i) (order_fast (u:=u) t) next).cost
    14 2 (fun i => rank_fee (u i) (R i))

end WideJob
end

end BSV2.RAM.Main.Job
