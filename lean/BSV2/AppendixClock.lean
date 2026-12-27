import BSV2.AppendixCap

/-!
A compositional polynomial bound with an exponent independent of the
cap. The explicit function clock is retained for instruction-level use.
-/
namespace BSV2.Appendix.Gen

def PolynomialTime (f : ℕ → ℕ) := ∃ d : ℕ, ∀ v : ℕ, 2 ≤ v → f v ≤ v^d

namespace PolynomialTime
variable {f g : ℕ → ℕ}

theorem constant (k : ℕ) : PolynomialTime (fun _ => k) :=
  ⟨k,fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _)⟩

theorem variableTime : PolynomialTime (fun v => v) := ⟨1,fun _ _ => (pow_one _).ge⟩

theorem add (h : PolynomialTime f) (k : PolynomialTime g) :
    PolynomialTime (fun v => f v + g v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨max i j+1,fun v hv => ?_⟩
  have h1 := (hi v hv).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have h2 := (hj v hv).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add h1 h2).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ hv))

theorem mul (h : PolynomialTime f) (k : PolynomialTime g) :
    PolynomialTime (fun v => f v * g v) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i+j,fun v hv => (Nat.mul_le_mul (hi v hv) (hj v hv)).trans_eq (pow_add _ _ _).symm⟩

theorem mono (h : PolynomialTime f) (hg : ∀ v, 2 ≤ v → g v ≤ f v) :
    PolynomialTime g := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun v hv => (hg v hv).trans (hi v hv)⟩

end PolynomialTime

theorem Calc.clock_polynomial (e : Calc) : PolynomialTime (fun v => e.clock v) := by
  induction e with
  | lit | var => exact PolynomialTime.constant _
  | op _ _ _ h k => exact (h.add k).add (.constant _)
  | save _ _ h k => exact (h.add k).add (.constant _)
  | branch _ _ _ h k l => exact ((h.add k).add l).add (.constant _)
  | fold _ _ _ h k l =>
    exact ((h.add k).add (PolynomialTime.variableTime.mul (l.add (.constant _)))).add
      (.constant _)

end BSV2.Appendix.Gen
