import BSV2.LunaRateShear
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open BSV2 RAM Tensor Cost Supply Filter
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)
noncomputable section

private theorem grow {X M a d : ℕ} (hx : 5 ≤ X) (hm : 0 < X^M)
    (ha : a ≤ X^M) (hd : d ≤ X^M) : a+d+3 ≤ X^(M+1) := by
  rw [pow_succ]
  nlinarith

theorem ceiling_bound (c : ℕ) : ∃ e, ∀ᶠ n : ℕ in atTop, ∀ S, Resolution n S →
    ∀ t ≤ (n+2)^c, ceiling (t+1) U.factor (width n S) U.degree ≤ (n+2)^e := by
  let M := max c 16
  refine ⟨3*(M+1)*U.degree,?_⟩
  filter_upwards [large_eventually,ell_to_top.eventually (eventually_ge_atTop U.factor)] with n hn hf
  intro S hs t ht
  let h := hn S hs
  let K := width n S
  have hx : 5 ≤ n+2 := by have := h.H_le; have := h.height; omega
  have hk : K+1 ≤ n := h.top_le.trans h.H_le
  have hv : U.factor ≤ n := hf.trans (h.high.trans h.H_le)
  have hN : limit (ell n) S ≤ n := (Large.limit_le n S).trans h.S_le
  have hpow : 2^K ≤ n := h.pow_le.trans hN
  have hsz : size U.factor K ≤ (n+2)^M := calc
    _ ≤ limit (ell n) S*H n^15 := height_size (hf.trans h.high) h.top_le h.height h.pow_le
    _ ≤ (n+2)^16 := by
      calc
        _ ≤ (n+2)*(n+2)^15 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by have := h.H_le; omega) _)
        _ = _ := by rw [← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hnM : n ≤ (n+2)^M :=
    (show n ≤ n+2 by omega).trans (Nat.le_self_pow (by dsimp [M]; omega) _)
  have htM : t ≤ (n+2)^M := ht.trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  have h₁ : t+1+size U.factor K+2 ≤ (n+2)^(M+1) := by
    have := grow hx (by positivity : 0 < (n+2)^M) htM hsz
    omega
  have h₂ : U.factor+K+2 ≤ (n+2)^(M+1) := by
    have := grow hx (by positivity : 0 < (n+2)^M) (hv.trans hnM) ((by omega : K ≤ n).trans hnM)
    omega
  have h₃ : 2^K ≤ (n+2)^(M+1) := hpow.trans (hnM.trans
    (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold ceiling
  calc
    _ ≤ (((n+2)^(M+1))*((n+2)^(M+1))*((n+2)^(M+1)))^U.degree :=
      Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃) _
    _ = _ := by rw [← pow_add,← pow_add,← pow_mul]; congr 1; ring

end
end BSV2.Appendix.Gen.Emit.Bank.UniformShear

