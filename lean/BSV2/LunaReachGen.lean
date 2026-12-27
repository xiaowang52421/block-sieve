import BSV2.LunaReachRate
import BSV2.LunaReachLimit

/-! Charge the actual generator control limit for each proposed code. -/
namespace BSV2.Row
open SparseCount Filter
variable {G e r b p q K h k n : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}
  {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem reachScan_limit_rate (hc : Bounds G (H n) (ell n) e r b p q α F f)
    (ps : List (Layer I)) (hl : Large (H n) (ell n) ps.length K)
    (hh : h ≤ H n) (hs : H n < h^2)
    (hlim : RAM.limit n^k * (H n)^2 ≤ 2^(h/2))
    (S : Finset (Address I)) (hS : S.card*2^h ≤ Fintype.card (Address I)) :
    (reachScanCost ps (b0 h ps.length (ell n)) S : ℝ) * (RAM.limit n : ℝ)^k * r * H n ≤
      (rate b (ell n) q ps.length : ℝ) * target e r (Fintype.card (Address I)) (H n) α h := by
  have hmul : RAM.limit n^k * H n ≤ RAM.limit n^k * (H n)^2 := by
    apply Nat.mul_le_mul_left
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Cost.H_pos n)
  have hpen : RAM.limit n^k * H n ≤ 2^(h-h/3) :=
    (hmul.trans hlim).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hfrac := reachScan_fraction hc.half hc.logarithm hc.axes ps (hl.sparse hs).1 S hS
  have hw : reachScanCost ps (b0 h ps.length (ell n)) S * RAM.limit n^k * r * H n ≤
      e*r*Fintype.card (Address I) := by
    calc
      _ = r * (reachScanCost ps (b0 h ps.length (ell n)) S * (RAM.limit n^k * H n)) := by ring
      _ ≤ r * (reachScanCost ps (b0 h ps.length (ell n)) S * 2^(h-h/3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpen)
      _ ≤ r * Fintype.card (Address I) := Nat.mul_le_mul_left _ hfrac
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hc.rank)
  have ht : (4:ℝ) ≤ rate b (ell n) q ps.length := by
    exact_mod_cast rate_four hc.half hc.modulus q ps.length
  calc
    _ ≤ (e:ℝ)*r*Fintype.card (Address I) := by exact_mod_cast hw
    _ ≤ 4*target e r (Fintype.card (Address I)) (H n) α h :=
      unit_target hc.nonneg hc.upper hc.height hh _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (target_nonneg ..)

theorem reachScan_limit_rate_eventually (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G e r b p q K h : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}
      {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)],
      Bounds G (H n) (ell n) e r b p q α F f →
      ∀ (ps : List (Layer I)), Large (H n) (ell n) ps.length K →
      h ≤ H n → H n < h^2 →
      ∀ S : Finset (Address I), S.card*2^h ≤ Fintype.card (Address I) →
      (reachScanCost ps (b0 h ps.length (ell n)) S : ℝ) * (RAM.limit n : ℝ)^k * r * H n ≤
        (rate b (ell n) q ps.length : ℝ) * target e r (Fintype.card (Address I)) (H n) α h := by
  filter_upwards [limit_pow_height_sq_le k] with n hn
  intro G e r b p q K h α F f I hfin hdec hc ps hl hh hs S hS
  exact reachScan_limit_rate hc ps hl hh hs (hn h hs) S hS

end BSV2.Row
