import BSV2.LunaReachGridNext

/-! A fixed simulation overhead can be paid by the row allowance. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary BSV2.RAM.Gen BSV2.RAM BSV2.Appendix.Gen.Emit Filter Supply
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {R S : X → ℕ} {Q : X → Mem → Prop}
theorem grid_absorb_dispatch
    (h : Scaled Γ (fun y => limit (u y).val.n) R Q)
    (ho : ∀ y, R y ≤ S y)
    (he : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∀ y, (u y).val.n = n →
      (R y+1)*limit n^k ≤ S y) :
    Work Γ S Q := by
  obtain ⟨k,h⟩ := h
  obtain ⟨B,hB⟩ := eventually_atTop.1 (he k)
  apply h.cost (.const ((B+2)^k+2))
  intro y
  by_cases hy : B ≤ (u y).val.n
  · have H := hB _ hy y rfl
    exact (Nat.succ_le_succ H).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have small : limit (u y).val.n ≤ B+2 :=
    ((u y).val.size.room).trans (by
      change (u y).val.P.n + 2 ≤ B+2
      change ¬ B ≤ (u y).val.P.n at hy
      omega)
  have e := Nat.mul_le_mul (Nat.succ_le_succ (ho y)) (Nat.pow_le_pow_left small k)
  change (R y+1)*limit (u y).val.n^k+1 ≤ (S y+1)*((B+2)^k+2)
  calc
    _ ≤ (S y+1)*(B+2)^k+(S y+1)*2 := Nat.add_le_add e (by omega)
    _ = _ := by ring

end
end BSV2.RAM.GridRun.Job.WideJob



