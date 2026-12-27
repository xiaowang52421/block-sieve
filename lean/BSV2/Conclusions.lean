import BSV2.Stages
import BSV2.Appendix

/-! No hypothesis about the complexity of a Fourier transform appears
in these statements. PrimeSupply is independent of the tensor kernel. -/
namespace BSV2.Cost
open Filter Asymptotics Kernel
variable {b p ν : ℕ} {α ε : ℝ}

theorem proved_radices : AllRadices := by
  intro α hα _ K _ l p d _ _ F B hl hh
  exact Appendix.cheap F B hl hh hα

theorem efficient_shear (hp : p.Prime) (hα : (1:ℝ)/2 < α) (ha : α ≤ 1) (ν : ℕ) :
    ∃ C : ℕ, ∀ j, ∃ v : ℕ, Feasible (R:=ZMod (p^(ν+1))) (Tensor.shearPower j) v ∧
      (v:ℝ) ≤ C*(2:ℝ)^j*((j:ℝ)+1)^α :=
  shear_constant (all_primes hp (by linarith : 0 ≤ α) (proved_radices α hα ha) ν)

theorem epsilon_schedule (hb : 2 ≤ b) (supply : PrimeSupply) (he : 0 < ε) (c : ℕ) :
    ∃ (j : ℕ) (X : Family b (fun _ => 1) (fun _ => 2*j)),
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ (fun n => (X.charge 1 c n:ℝ)) =O[atTop] goalRate ε :=
  fixed_schedule hb supply proved_radices he c

theorem subpower_schedule (hb : 2 ≤ b) (supply : PrimeSupply) (c : ℕ) :
    ∃ (spent : ℕ → ℕ) (X : Family b (fun _ => 1) (den spent)),
      StageBounds b spent ∧
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ ∀ ε : ℝ, 0 < ε →
        (fun n => (X.charge 1 c n:ℝ)) =o[atTop] goalRate ε :=
  single_schedule hb supply proved_radices c

end BSV2.Cost
