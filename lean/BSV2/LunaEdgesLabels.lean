import BSV2.Harmonic

namespace BSV2.Grid

theorem log_linear_bounds {d : ℝ} (hd : 0 ≤ d) :
    d - d^2 ≤ Real.log (1+d) ∧ Real.log (1+d) ≤ d := by
  have hp : 0 < 1+d := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hp
  have he : 1 - (1+d)⁻¹ = d / (1+d) := by
    field_simp
    ring
  rw [he] at hl
  constructor
  · apply le_trans _ hl
    apply (le_div_iff₀ hp).2
    nlinarith [pow_nonneg hd 3]
  · linarith [Real.log_le_sub_one_of_pos hp]

def midpointA (C : ℕ → ℕ → ℕ) (N x : ℕ) : ℕ :=
  let q := slot N x
  let t := 2^(Nat.log 2 x)
  C N q + N^3 * (N*x-q*t) / (q*t)

def midpointRaw (C : ℕ → ℕ → ℕ) (N S x : ℕ) : ℕ :=
  16*S*Nat.log 2 x + 16*S*midpointA C N x / C N (2*N)

theorem midpointA_bounds (C : ℕ → ℕ → ℕ) {N x : ℕ}
    (hN : 0 < N) (hx : 0 < x)
    (hC : ∀ j, N ≤ j → j ≤ 2*N →
      (N:ℝ)^3 * Real.log ((j:ℝ)/N) - 2*N ≤ (C N j:ℝ) ∧
      (C N j:ℝ) ≤ (N:ℝ)^3 * Real.log ((j:ℝ)/N) + 2*N) :
    (N:ℝ)^3 * Real.log ((x:ℝ) / 2^(Nat.log 2 x)) - 4*N ≤
        (midpointA C N x : ℝ) ∧
    (midpointA C N x : ℝ) ≤
        (N:ℝ)^3 * Real.log ((x:ℝ) / 2^(Nat.log 2 x)) + 4*N := by
  let q := slot N x
  let t := 2^(Nat.log 2 x)
  have ht : 0 < t := pow_pos (by decide) _
  have hq : N ≤ q ∧ q < 2*N := slot_range hN hx
  have hqt : q*t ≤ N*x := by
    exact Nat.div_mul_le_self _ _
  have hqt' : N*x < (q+1)*t := by
    have h := Nat.lt_mul_div_succ (N*x) ht
    simpa only [q, t, slot, Nat.mul_comm] using h
  let d : ℝ := ((N*x-q*t:ℕ):ℝ)/(q*t:ℕ)
  have hq' : 0 < q := hN.trans_le hq.1
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1/(N:ℝ) := by
    dsimp [d]
    rw [div_le_div_iff₀ (by exact_mod_cast (Nat.mul_pos hq' ht))
      (by exact_mod_cast hN)]
    rw [Nat.cast_sub hqt]
    push_cast
    have ha : (N:ℝ)*x ≤ ((q:ℝ)+1)*t := by exact_mod_cast hqt'.le
    have hb : (N:ℝ) ≤ q := by exact_mod_cast hq.1
    have hc : 0 ≤ (N:ℝ) := by positivity
    nlinarith [mul_nonneg (show 0 ≤ ((q:ℝ)+1)*t - N*x by linarith) hc,
      mul_nonneg (show 0 ≤ (q:ℝ)-N by linarith) (show 0 ≤ (t:ℝ) by positivity)]
  have hlog : Real.log ((x:ℝ)/t) = Real.log ((q:ℝ)/N) + Real.log (1+d) := by
    rw [← Real.log_mul (by positivity : (q:ℝ)/N ≠ 0) (by positivity : 1+d ≠ 0)]
    congr 1
    dsimp [d]
    rw [Nat.cast_sub hqt]
    push_cast
    field_simp
    ring
  have hc := hC q hq.1 hq.2.le
  have hl := log_linear_bounds hd
  have hf := floor_bracket (u:=N^3*(N*x-q*t)) (Nat.mul_pos hq' ht)
  rw [Nat.cast_mul, Nat.cast_pow] at hf
  have hdf : ((N^3*(N*x-q*t)/(q*t):ℕ):ℝ) ≤ (N:ℝ)^3*d ∧
        (N:ℝ)^3*d < ((N^3*(N*x-q*t)/(q*t):ℕ):ℝ)+1 := by
    simpa only [d, Nat.cast_mul, mul_div_assoc] using hf
  have hmul₁ := mul_le_mul_of_nonneg_left hl.1 (show 0 ≤ (N:ℝ)^3 by positivity)
  have hmul₂ := mul_le_mul_of_nonneg_left hl.2 (show 0 ≤ (N:ℝ)^3 by positivity)
  have hd2 : (N:ℝ)^3*d^2 ≤ N := by
    have hp : 0 < (N:ℝ) := by exact_mod_cast hN
    have hsq : d^2 ≤ (1/(N:ℝ))^2 := pow_le_pow_left₀ hd hd' _
    calc
      _ ≤ (N:ℝ)^3 * (1/N)^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = N := by field_simp
  change _ ≤ (midpointA C N x:ℝ) ∧ (midpointA C N x:ℝ) ≤ _
  rw [show (x:ℝ) / 2^(Nat.log 2 x) = (x:ℝ)/t by simp [t], hlog]
  change _ ≤ ((C N q + N^3*(N*x-q*t)/(q*t):ℕ):ℝ) ∧
    ((C N q + N^3*(N*x-q*t)/(q*t):ℕ):ℝ) ≤ _
  push_cast
  constructor <;> nlinarith [show (1:ℝ) ≤ N by exact_mod_cast hN]

end BSV2.Grid

namespace BSV2.Grid

theorem midpointRaw_error (C : ℕ → ℕ → ℕ) {N S x : ℕ}
    (hN : 4 ≤ N) (hS : 512*S ≤ N^2) (hx : 0 < x)
    (hC : ∀ j, N ≤ j → j ≤ 2*N →
      (N:ℝ)^3 * Real.log ((j:ℝ)/N) - 2*N ≤ (C N j:ℝ) ∧
      (C N j:ℝ) ≤ (N:ℝ)^3 * Real.log ((j:ℝ)/N) + 2*N) :
    16*S*Real.logb 2 x - 2 ≤ (midpointRaw C N S x : ℝ) ∧
    (midpointRaw C N S x : ℝ) ≤ 16*S*Real.logb 2 x + 2 := by
  let D := C N (2*N)
  let a := midpointA C N x
  let f := frac x
  have hp : 0 < N := by omega
  have hp' : (0:ℝ) < N := by exact_mod_cast hp
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hs' : (512:ℝ)*S ≤ (N:ℝ)^2 := by exact_mod_cast hS
  have hf := frac_bounds hx
  have ha := midpointA_bounds C hp hx hC
  rw [← scaled_frac hx] at ha
  have hD := hC (2*N) (by omega) le_rfl
  have hlog : Real.log (((2*N:ℕ):ℝ)/N) = Real.log 2 := by
    congr 1
    push_cast
    field_simp
  rw [hlog] at hD
  change (N:ℝ)^3 * (f * Real.log 2) - 4*N ≤ (a:ℝ) ∧
    (a:ℝ) ≤ (N:ℝ)^3 * (f * Real.log 2) + 4*N at ha
  change (N:ℝ)^3 * Real.log 2 - 2*N ≤ (D:ℝ) ∧
    (D:ℝ) ≤ (N:ℝ)^3 * Real.log 2 + 2*N at hD
  change 0 ≤ f ∧ f ≤ 1 at hf
  have hDl : (N:ℝ)^3 / 4 ≤ D := by
    have hl := mul_le_mul_of_nonneg_left ln_two_lower (show 0 ≤ (N:ℝ)^3 by positivity)
    have hn3 : 8*(N:ℝ) ≤ (N:ℝ)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (N:ℝ) by positivity)
        (show 0 ≤ (N:ℝ)^2-8 by nlinarith)]
    linarith [hD.1]
  have hDp : 0 < (D:ℝ) := lt_of_lt_of_le (by positivity) hDl
  have hdiff : -(6*(N:ℝ)) ≤ (a:ℝ)-f*D ∧ (a:ℝ)-f*D ≤ 6*N := by
    have hl := mul_le_mul_of_nonneg_left hD.1 hf.1
    have hu := mul_le_mul_of_nonneg_left hD.2 hf.1
    have hm := mul_le_mul_of_nonneg_right hf.2 (show (0:ℝ) ≤ 2*N by positivity)
    constructor <;> nlinarith only [ha.1,ha.2,hl,hu,hm]
  have hbound : (96:ℝ)*S*N ≤ D := by
    have h := mul_le_mul_of_nonneg_right hs' (show (0:ℝ) ≤ N by positivity)
    nlinarith only [h,hDl]
  have hl := mul_le_mul_of_nonneg_left hdiff.1 (show (0:ℝ) ≤ 16*S by positivity)
  have hu := mul_le_mul_of_nonneg_left hdiff.2 (show (0:ℝ) ≤ 16*S by positivity)
  have hl' : 16*(S:ℝ)*f - 1 ≤ 16*S*a / (D:ℝ) := by
    apply (le_div_iff₀ hDp).2
    nlinarith only [hl,hbound]
  have hu' : 16*(S:ℝ)*a / (D:ℝ) ≤ 16*S*f + 1 := by
    apply (div_le_iff₀ hDp).2
    nlinarith only [hu,hbound]
  have hDn : 0 < D := by exact_mod_cast hDp
  have hb := floor_bracket (u:=16*S*a) hDn
  push_cast at hb
  have hEq : (Nat.log 2 x : ℝ) + f = Real.logb 2 x := by
    unfold f frac
    ring
  change 16*(S:ℝ)*Real.logb 2 x - 2 ≤
    ((16*S*Nat.log 2 x + 16*S*a/D:ℕ):ℝ) ∧
    ((16*S*Nat.log 2 x + 16*S*a/D:ℕ):ℝ) ≤ 16*S*Real.logb 2 x + 2
  push_cast
  rw [← hEq]
  constructor <;> linarith

end BSV2.Grid
