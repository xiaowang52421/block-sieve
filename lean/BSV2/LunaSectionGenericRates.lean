import BSV2.LunaSectionGenericWords

/-! Fixed polynomial grid volumes give a uniform cost bound for the
unpadded bank. -/
namespace BSV2.Appendix.Gen.Emit.Bank.UniformShear
open RAM Cost Filter
variable {b : ℕ} [NeZero b] {α : ℝ} (U : UniformShear b α)

theorem generic_log_le {n N c : ℕ} (hn : 0 < n) (hN : N ≤ (n+2)^c) :
    Nat.log 2 N ≤ (c+2)*3*H n := by
  have hh := H_pos n
  have hn' : n < 2^(2*H n) :=
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).trans_le
      (Nat.pow_le_pow_right (by decide) (log_n_le hn))
  have hp : 2 ≤ 2^(2*H n) :=
    (show 2=2^1 by decide).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn2 : n+2 ≤ 2^(3*H n) := by
    calc
      n+2 ≤ 2^(2*H n+1) := by rw [pow_succ]; omega
      _ ≤ 2^(3*H n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : N ≤ 2^((3*H n)*c) := by
    rw [pow_mul]
    exact hN.trans (Nat.pow_le_pow_left hn2 _)
  have hl := Nat.log_mono_right (b:=2) hpow
  rw [Nat.log_pow (by decide : 1<2)] at hl
  exact hl.trans (by nlinarith)

private theorem genOverhead {h k : ℕ} (hh : 100 ≤ h) (hk : k ≤ h^2) :
    8*k+100 ≤ h^4 := by
  have h2 : 100 ≤ h^2 := by nlinarith
  calc
    8*k+100 ≤ 8*h^2+h^2 := by omega
    _ ≤ h^2*h^2 := by nlinarith
    _ = h^4 := by ring

theorem generic_rates (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N, 0 < N → N ≤ (n+2)^c →
      U.prepTime (Nat.log 2 N) ≤ N*(H n)^(4*U.degree+50) ∧
      1+U.bankWords (Nat.log 2 N) ≤ N*(H n)^(4*U.degree+50) ∧
      3*size U.factor (Nat.log 2 N) ≤ N*(H n)^(4*U.degree+50) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),
    H_to_top.eventually (eventually_ge_atTop (max 100 (max U.factor (3*(c+2)+2))))] with n hn hh
  intro N hN hNc
  let h := H n
  let T := (c+2)*3*h
  let k := Nat.log 2 N
  let R := N*h^(4*U.degree+48)
  have h100 : 100 ≤ h := (le_max_left ..).trans hh
  have hf : U.factor ≤ h := (le_max_left ..).trans ((le_max_right ..).trans hh)
  have hc : 3*(c+2)+2 ≤ h := (le_max_right ..).trans ((le_max_right ..).trans hh)
  have hT : T+2 ≤ h^2 := by
    have hmul := Nat.mul_le_mul_right h hc
    dsimp [T]
    nlinarith only [hmul,h100]
  have hkh : k ≤ T := generic_log_le (by omega : 0 < n) hNc
  have hk : k ≤ h^2 := hkh.trans (by omega)
  have hTh : h ≤ T := by
    dsimp [T]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hfT : U.factor ≤ T := hf.trans hTh
  have hkT : k ≤ 2*T := hkh.trans (by omega)
  have hp : 2^k ≤ N := Nat.pow_log_le_self _ hN.ne'
  have hbds := generic_bounds (v:=U.factor) (d:=U.degree) (t:=0) hfT hkT hp
  have hpow : (T+2)^(2*U.degree+24) ≤ h^(4*U.degree+48) := by
    calc
      _ ≤ (h^2)^(2*U.degree+24) := Nat.pow_le_pow_left hT _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hdur : duration U.factor k U.degree ≤ R :=
    hbds.1.trans (Nat.mul_le_mul_left _ hpow)
  have hbank : U.bankWords k ≤ R :=
    hbds.2.1.trans (Nat.mul_le_mul_left _ hpow)
  have hR : 0 < R := Nat.mul_pos hN (pow_pos (by omega : 0 < h) _)
  have h4 : h^4 ≤ R :=
    (Nat.pow_le_pow_right (by omega : 0 < h) (by omega : 4 ≤ 4*U.degree+48)).trans
      (Nat.le_mul_of_pos_left _ hN)
  have hover := (genOverhead h100 hk).trans h4
  have h3R : 3*R ≤ N*h^(4*U.degree+50) := by
    calc
      _ = N*(h^(4*U.degree+48)*3) := by dsimp only [R]; ac_rfl
      _ ≤ N*(h^(4*U.degree+48)*h^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by nlinarith : 3 ≤ h^2))
      _ = _ := by rw [← pow_add]
  have hsize : size U.factor k ≤ R :=
    (Nat.le_add_right _ _).trans hbank
  change U.prepTime k ≤ N*h^(4*U.degree+50) ∧
    1+U.bankWords k ≤ N*h^(4*U.degree+50) ∧ 3*size U.factor k ≤ N*h^(4*U.degree+50)
  refine ⟨?_,?_,(Nat.mul_le_mul_left _ hsize).trans h3R⟩
  · unfold prepTime
    omega
  · omega

end BSV2.Appendix.Gen.Emit.Bank.UniformShear