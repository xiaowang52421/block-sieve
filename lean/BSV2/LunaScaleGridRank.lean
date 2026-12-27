import BSV2.LunaScaleGridTest
import BSV2.LunaScaleGridRankBound

/-! Charge each coordinate visit to a fixed power of the word limit. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit Finset
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {dst loc R : X → ℕ}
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

end
end BSV2.RAM.GridRun.Job.WideJob
