import BSV2.Harmonic

namespace BSV2.Grid
open Finset
variable {x N S n : ℕ}

theorem lookup_error (hN : 0 < N) (hx : 0 < x) :
    frac x * cumulative N (2*N) - 3*N ≤ (cumulative N (slot N x):ℝ) ∧
    (cumulative N (slot N x):ℝ) ≤ frac x * cumulative N (2*N) + 3*N := by
  have hj := slot_range hN hx
  have hd := cumulative_error hN (by omega : N ≤ 2*N) le_rfl
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)] at hd
  have he := cumulative_error hN hj.1 hj.2.le
  have hl := mul_le_mul_of_nonneg_left (slot_error hN hx).1 (sq_nonneg (N:ℝ))
  have hr := mul_le_mul_of_nonneg_left (slot_error hN hx).2 (sq_nonneg (N:ℝ))
  have hq : (N:ℝ)^2 * (1/(N:ℝ)) = N := by field_simp
  rw [mul_add, hq] at hr
  have hf := frac_bounds hx
  have hl' := mul_le_mul_of_nonneg_left hd.1 hf.1
  have hr' := mul_le_mul_of_nonneg_left hd.2 hf.1
  have hN' : 0 ≤ (N:ℝ) := by positivity
  have ha := mul_le_mul_of_nonneg_right hf.2 hN'
  constructor <;> linarith

theorem denominator (hN : 4 ≤ N) : (N:ℝ)^2/4 ≤ cumulative N (2*N) := by
  have hN' : 0 < N := by omega
  have hN'' : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hd := cumulative_error hN' (by omega : N ≤ 2*N) le_rfl
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity : (N:ℝ) ≠ 0)] at hd
  have hu := mul_le_mul_of_nonneg_left ln_two_lower (sq_nonneg (N:ℝ))
  nlinarith

def raw (S x : ℕ) :=
  let N := 256*S
  16*S*Nat.log 2 x + (16*S*cumulative N (slot N x)) / cumulative N (2*N)

/-- Sixteen units per label unit. The denominator is shared over the entire input. -/
theorem raw_error (hs : 0 < S) (hx : 0 < x) :
    16*S*Real.logb 2 x - 2 ≤ raw S x ∧
    (raw S x:ℝ) ≤ 16*S*Real.logb 2 x + 2 := by
  let N := 256*S
  have hN : 4 ≤ N := by unfold N; omega
  have hN' : 0 < N := by omega
  have hd := denominator hN
  have hq : (16:ℝ)*S*(3*N) ≤ cumulative N (2*N) := by
    apply le_trans _ hd
    unfold N
    push_cast
    nlinarith [sq_nonneg (S:ℝ)]
  have hp : 0 < (cumulative N (2*N):ℝ) := lt_of_lt_of_le (by positivity) hd
  have hp' : 0 < cumulative N (2*N) := by exact_mod_cast hp
  have he := lookup_error hN' hx
  have h1 := mul_le_mul_of_nonneg_left he.1 (by positivity : (0:ℝ) ≤ 16*S)
  have h2 := mul_le_mul_of_nonneg_left he.2 (by positivity : (0:ℝ) ≤ 16*S)
  have h3 : (16:ℝ)*S*frac x - 1 ≤ 16*S*cumulative N (slot N x) / (cumulative N (2*N):ℝ) := by
    rw [le_div_iff₀ hp]
    linarith
  have h4 : (16:ℝ)*S*cumulative N (slot N x) / (cumulative N (2*N):ℝ) ≤ 16*S*frac x + 1 := by
    rw [div_le_iff₀ hp]
    linarith
  have hf := floor_bracket (u:=16*S*cumulative N (slot N x)) hp'
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hf
  unfold frac at h3 h4
  change 16*S*Real.logb 2 x - 2 ≤
      ((16*S*Nat.log 2 x + 16*S*cumulative N (slot N x)/cumulative N (2*N):ℕ):ℝ) ∧
      ((16*S*Nat.log 2 x + 16*S*cumulative N (slot N x)/cumulative N (2*N):ℕ):ℝ)
        ≤ 16*S*Real.logb 2 x + 2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  constructor <;> linarith

def rounded (a b : ℕ) := (a + 24 - b) / 16

theorem round_error {a b : ℕ} {y : ℝ} (hy : 0 ≤ y)
    (h1 : 16*y - 4 ≤ (a:ℝ) - b) (h2 : (a:ℝ) - b ≤ 16*y + 4) :
    y ≤ rounded a b ∧ (rounded a b:ℝ) ≤ y + 2 := by
  have hs : (b:ℝ) ≤ a + 24 := by linarith
  have hs' : b ≤ a + 24 := by exact_mod_cast hs
  have hf := floor_bracket (u:=a+24-b) (by decide : 0 < 16)
  rw [Nat.cast_sub hs', Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat] at hf
  unfold rounded
  constructor <;> linarith

def inputTag (S x : ℕ) := rounded (raw S x) 0

def outputTag (n S x : ℕ) := rounded (16*cutoff n S + raw S x) (raw S n)

theorem inputTag_error (hs : 0 < S) (hx : 0 < x) :
    S * Real.logb 2 x ≤ inputTag S x ∧
    (inputTag S x:ℝ) ≤ S * Real.logb 2 x + 2 := by
  have hl := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ x by exact_mod_cast hx)
  have he := raw_error hs hx
  apply round_error (by positivity)
  · rw [Nat.cast_zero]; linarith
  · rw [Nat.cast_zero]; linarith

theorem outputTag_error (hs : 0 < S) (hn : 0 < n) (hx : 0 < x) :
    (cutoff n S:ℝ) + S * (Real.logb 2 x - Real.logb 2 n) ≤ outputTag n S x ∧
    (outputTag n S x:ℝ) ≤ (cutoff n S:ℝ) + S * (Real.logb 2 x - Real.logb 2 n) + 2 := by
  have hl := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ x by exact_mod_cast hx)
  have he := raw_error hs hx
  have hn' := raw_error hs hn
  have h : 0 ≤ (cutoff n S:ℝ) + S * (Real.logb 2 x - Real.logb 2 n) := by
    have hu := mul_le_mul_of_nonneg_left (log_n_bounds hn).2.le (Nat.cast_nonneg (α:=ℝ) S)
    unfold cutoff
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S) hl]
  apply round_error h
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith

/-- A concrete integer-only instantiation of the label interface. -/
def labels (n S : ℕ) (hs : 32 ≤ S) (hu : S ≤ n.sqrt) : Labels n S where
  A := inputTag S
  C := outputTag n S
  small := hs
  large := hu
  errA := fun _ h => inputTag_error (by omega) (mem_initial.mp h).1
  errC := fun _ h => outputTag_error (by omega) (Nat.sqrt_pos.mp (by omega)) (mem_initial.mp h).1

end BSV2.Grid

