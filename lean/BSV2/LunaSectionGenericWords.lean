import BSV2.LunaSectionGenericProgram

/-! Word bounds for the unpadded installation, with a constant exponent
depending only on the fixed generator. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
  {N t B : ℕ}

def genericWordDegree : ℕ := (U.factor+3)*(24*U.degree+32)

private theorem genBase (t N f : ℕ) :
    (t+1)+N+(N+f+2)+2 ≤ (t+N+2)^(f+3) := by
  have hd : 2 ≤ t+N+2 := by omega
  have hf : f+3 ≤ (t+N+2)^(f+2) :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hd _)
  calc
    _ ≤ (t+N+2)*(f+3) := by nlinarith
    _ ≤ (t+N+2)*((t+N+2)^(f+2)) := Nat.mul_le_mul_left _ hf
    _ = (t+N+2)^(f+3) := by
      rw [show f+3=(f+2)+1 by omega,pow_succ (t+N+2) (f+2)]
      exact Nat.mul_comm ..

theorem generic_words (hN : 0 < N) :
    2*(N+2) ≤ (t+N+2)^U.genericWordDegree ∧
    t+1+U.bankWords (Nat.log 2 N) ≤ (t+N+2)^U.genericWordDegree ∧
    ceiling (t+1) U.factor (Nat.log 2 N) U.degree ≤ (t+N+2)^U.genericWordDegree := by
  let H := N+U.factor+2
  have hv : U.factor ≤ H := by dsimp [H]; omega
  have hg : Nat.log 2 N ≤ 2*H := (Nat.log_le_self ..).trans (by dsimp [H]; omega)
  have h := generic_bounds (v:=U.factor) (d:=U.degree) (t:=t+1) hv hg
    (Nat.pow_log_le_self 2 hN.ne')
  have hc : ((t+1)+N+H+2)^(24*U.degree+32) ≤ (t+N+2)^U.genericWordDegree := by
    calc
      _ ≤ ((t+N+2)^(U.factor+3))^(24*U.degree+32) :=
        Nat.pow_le_pow_left (genBase t N U.factor) _
      _ = _ := by rw [← pow_mul]; rfl
  have hf : 2 ≤ U.genericWordDegree := by unfold genericWordDegree; nlinarith
  refine ⟨?_,h.2.2.1.trans hc,h.2.2.2.trans hc⟩
  calc
    2*(N+2) ≤ (t+N+2)^2 := by nlinarith
    _ ≤ (t+N+2)^U.genericWordDegree := Nat.pow_le_pow_right (by omega) hf

theorem genericPrep_bounded (s m : Mem) (hN : 0 < N)
    (hb : (t+N+2)^U.genericWordDegree ≤ B) :
    ∃ w, Cmd.Runs m (params s t e N) B (U.prepTime (Nat.log 2 N)) w U.genericPrep ∧
      Keeps t (1+U.bankWords (Nat.log 2 N)) m w ∧ (U.plan t (Nat.log 2 N)).ready w := by
  have h := U.generic_words (t:=t) hN
  exact U.genericPrep_ok s m hN (h.1.trans hb) (h.2.1.trans hb) (h.2.2.trans hb)

end BSV2.Appendix.Gen.Emit.Bank.UniformShear