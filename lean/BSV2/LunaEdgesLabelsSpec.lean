import BSV2.LunaEdgesLabels
import BSV2.Grid

namespace BSV2.Grid

def inputFrom (r : ℕ → ℕ) (x : ℕ) := rounded (r x) 0

def outputFrom (n S : ℕ) (r : ℕ → ℕ) (x : ℕ) :=
  rounded (16*cutoff n S + r x) (r n)

theorem inputFrom_error {S : ℕ} (r : ℕ → ℕ) (hs : 0 < S)
    (hr : ∀ x : ℕ, 0 < x → 16*S*Real.logb 2 x - 2 ≤ (r x:ℝ) ∧
      (r x:ℝ) ≤ 16*S*Real.logb 2 x + 2) {x : ℕ} (hx : 0 < x) :
    S*Real.logb 2 x ≤ inputFrom r x ∧
      (inputFrom r x:ℝ) ≤ S*Real.logb 2 x + 2 := by
  have hl := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ x by exact_mod_cast hx)
  have he := hr x hx
  unfold inputFrom
  apply round_error (by positivity)
  · rw [Nat.cast_zero]; linarith
  · rw [Nat.cast_zero]; linarith

theorem outputFrom_error {n S : ℕ} (r : ℕ → ℕ) (hn : 0 < n)
    (hr : ∀ x : ℕ, 0 < x → 16*S*Real.logb 2 x - 2 ≤ (r x:ℝ) ∧
      (r x:ℝ) ≤ 16*S*Real.logb 2 x + 2) {x : ℕ} (hx : 0 < x) :
    (cutoff n S:ℝ) + S*(Real.logb 2 x - Real.logb 2 n) ≤ outputFrom n S r x ∧
    (outputFrom n S r x:ℝ) ≤ (cutoff n S:ℝ) +
      S*(Real.logb 2 x - Real.logb 2 n) + 2 := by
  have hl := Real.logb_nonneg (show (1:ℝ)<2 by norm_num)
    (show (1:ℝ) ≤ x by exact_mod_cast hx)
  have he := hr x hx
  have hn' := hr n hn
  have h : 0 ≤ (cutoff n S:ℝ) + S*(Real.logb 2 x - Real.logb 2 n) := by
    have hu := mul_le_mul_of_nonneg_left (log_n_bounds hn).2.le (Nat.cast_nonneg (α:=ℝ) S)
    unfold cutoff
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) S) hl]
  unfold outputFrom
  apply round_error h
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith

def labelsFrom (n S : ℕ) (hs : 32 ≤ S) (hu : S ≤ n.sqrt) (r : ℕ → ℕ)
    (hr : ∀ x : ℕ, 0 < x → 16*S*Real.logb 2 x - 2 ≤ (r x:ℝ) ∧
      (r x:ℝ) ≤ 16*S*Real.logb 2 x + 2) : Labels n S where
  A := inputFrom r
  C := outputFrom n S r
  small := hs
  large := hu
  errA := fun _ h => inputFrom_error r (by omega) hr (mem_initial.mp h).1
  errC := fun _ h => outputFrom_error r (Nat.sqrt_pos.mp (by omega : 0 < n.sqrt)) hr (mem_initial.mp h).1

def midpointLabels (C : ℕ → ℕ → ℕ) (n S N : ℕ) (hs : 32 ≤ S)
    (hu : S ≤ n.sqrt) (hN : 4 ≤ N) (hS : 512*S ≤ N^2)
    (hC : ∀ j, N ≤ j → j ≤ 2*N →
      (N:ℝ)^3 * Real.log ((j:ℝ)/N) - 2*N ≤ (C N j:ℝ) ∧
      (C N j:ℝ) ≤ (N:ℝ)^3 * Real.log ((j:ℝ)/N) + 2*N) : Labels n S :=
  labelsFrom n S hs hu (midpointRaw C N S) (fun _ hx => midpointRaw_error C hN hS hx hC)

end BSV2.Grid

