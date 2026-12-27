import BSV2.ShortCost

/-!
Explicit recursive allowance for constructing the gate tables in Lemma 2.3.
The local coefficient C and exponent D may depend on the concrete ring
implementation. The polynomial bound holds for each fixed choice.
-/
namespace BSV2.ShortCost
variable {lam u : ℕ}

def generatorWork (lam C D : ℕ) (hl : lam=2 ∨ lam=3) (u : ℕ) : ℕ :=
  if _h : 32 < bits u then
    radix lam u * generatorWork lam C D hl (degree lam u) + C*(u+1)^D
  else C*(u+1)^D
termination_by u
decreasing_by exact recursive_smaller hl _h

theorem generatorWork_small (hl : lam=2 ∨ lam=3) (C D : ℕ) (hu : bits u ≤ 32) :
    generatorWork lam C D hl u = C*(u+1)^D := by
  rw [generatorWork, dite_eq_right (by omega)]

theorem generatorWork_large (hl : lam=2 ∨ lam=3) (C D : ℕ) (hu : 32 < bits u) :
    generatorWork lam C D hl u =
      radix lam u * generatorWork lam C D hl (degree lam u) + C*(u+1)^D := by
  rw [generatorWork,dite_eq_left hu]

theorem generatorWork_le (hl : lam=2 ∨ lam=3) (C D u : ℕ) :
    generatorWork lam C D hl u ≤ 2*C*(u+1)^(D+4) :=
  generator_le hl C D _ (fun _ hu => (generatorWork_small hl C D hu).le)
    (fun _ hu => (generatorWork_large hl C D hu).le) u

theorem le_generatorWork (hl : lam=2 ∨ lam=3) (C D : ℕ) (f : ℕ → ℕ)
    (hbase : ∀ x, bits x ≤ 32 → f x ≤ C*(x+1)^D)
    (hstep : ∀ x, 32 < bits x → f x ≤ radix lam x * f (degree lam x) + C*(x+1)^D)
    (u : ℕ) : f u ≤ generatorWork lam C D hl u := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases hu : 32 < bits u
    · rw [generatorWork_large hl C D hu]
      exact (hstep u hu).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (ih _ (recursive_smaller hl hu))) _)
    · rw [generatorWork_small hl C D (by omega)]
      exact hbase u (by omega)

end BSV2.ShortCost
