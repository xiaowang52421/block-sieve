import BSV2.APR
import BSV2.Conclusions

/-! Arithmetic correctness and accounting for the three schedules.
The charges here are the existing component budgets of Family.
They do not constitute an instruction count for a RAM program. -/
namespace BSV2.Cost
open Filter Asymptotics
variable {b : ℕ} {ε : ℝ}

theorem quarter_schedule_unconditional (hb : 2 ≤ b) (c : ℕ) :
    ∃ X : Family b (fun _ => 1) (fun _ => 4),
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 0 c ∧
      (fun n => (X.charge 0 c n:ℝ)) =O[atTop] classical (exponentCap b 0) :=
  quarter_schedule hb prime_supply c

theorem epsilon_schedule_unconditional (hb : 2 ≤ b) (he : 0 < ε) (c : ℕ) :
    ∃ (j : ℕ) (X : Family b (fun _ => 1) (fun _ => 2*j)),
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ (fun n => (X.charge 1 c n:ℝ)) =O[atTop] goalRate ε :=
  epsilon_schedule hb prime_supply he c

theorem subpower_schedule_unconditional (hb : 2 ≤ b) (c : ℕ) :
    ∃ (spent : ℕ → ℕ) (X : Family b (fun _ => 1) (den spent)),
      StageBounds b spent ∧
      (∀ n (f g F G : ℕ → ZMod b), OnTable n F (pref f) → OnTable n G (pref g) →
        OnTable n (X.compute n F G) (pref (dirMul f g))) ∧
      X.Chosen 1 c ∧ ∀ ε : ℝ, 0 < ε →
        (fun n => (X.charge 1 c n:ℝ)) =o[atTop] goalRate ε :=
  subpower_schedule hb prime_supply c

end BSV2.Cost
