import BSV2.LunaReachCost
import BSV2.SparseCount

/-! The scan bound remains small when each proposal costs a fixed power of H. -/
namespace BSV2.Row
open SparseCount
variable {G H ell h e r b p q K c N : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}
  {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem reachScan_fraction (he : 1 ≤ ell) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (ps : List (Layer I)) (hd : divisor ps.length ell ≤ h)
    (S : Finset (Address I)) (hS : S.card*2^h ≤ N) :
    reachScanCost ps (b0 h ps.length ell) S * 2^(h-h/3) ≤ N := by
  calc
    _ ≤ (S.card * 2^(h/3)) * 2^(h-h/3) :=
      Nat.mul_le_mul_right _ ((reachScanCost_le ..).trans
        (Nat.mul_le_mul_left _ (budget_le he hH hG hd)))
    _ = S.card * 2^h := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : h/3 ≤ h)]
    _ ≤ _ := hS

theorem reachPenalty_absorb (hH : H < 2^ell) (hk : 2*(c+1)*ell ≤ h) :
    H^c * H ≤ 2^(h-h/3) := by
  calc
    _ ≤ (2^ell)^c * 2^ell := Nat.mul_le_mul (Nat.pow_le_pow_left hH.le _) hH.le
    _ = 2^(ell*(c+1)) := by rw [← pow_mul, ← pow_add]; congr 1
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hx : 2*(ell*(c+1)) ≤ h := by
        calc
          _ = 2*(c+1)*ell := by ring
          _ ≤ _ := hk
      omega

theorem reachScan_poly_le (he : 1 ≤ ell) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (ps : List (Layer I)) (hd : divisor ps.length ell ≤ h) (hk : 2*(c+1)*ell ≤ h)
    (S : Finset (Address I)) (hS : S.card*2^h ≤ N) :
    reachScanCost ps (b0 h ps.length ell) S * H^c * H ≤ N := by
  calc
    _ = reachScanCost ps (b0 h ps.length ell) S * (H^c * H) := by ring
    _ ≤ reachScanCost ps (b0 h ps.length ell) S * 2^(h-h/3) :=
      Nat.mul_le_mul_left _ (reachPenalty_absorb hH hk)
    _ ≤ _ := reachScan_fraction he hH hG ps hd S hS

/-- The fixed power cost is uniform in the input under the existing sparse guard. -/
theorem reachScan_rate (hc : Bounds G H ell e r b p q α F f)
    (ps : List (Layer I)) (hl : Large H ell ps.length K) (hh : h ≤ H)
    (hs : H < h^2) (hcK : c ≤ K) (S : Finset (Address I))
    (hS : S.card*2^h ≤ Fintype.card (Address I)) :
    ((reachScanCost ps (b0 h ps.length ell) S * H^c * r : ℕ) : ℝ) * H ≤
      (rate b ell q ps.length : ℝ) * target e r (Fintype.card (Address I)) H α h := by
  have he : ell ≤ ell^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by have := hc.half; omega : 0 < ell)
      (by decide : 1 ≤ 3)
  have hk : 2*(c+1)*ell ≤ h :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega : c+1 ≤ 9*K+1)) he).trans
      (hl.sparse hs).2
  have hp := reachScan_poly_le hc.half hc.logarithm hc.axes ps (hl.sparse hs).1 hk S hS
  have hw : reachScanCost ps (b0 h ps.length ell) S * H^c * r * H ≤
      e*r*Fintype.card (Address I) := by
    calc
      _ = r * (reachScanCost ps (b0 h ps.length ell) S * H^c * H) := by ring
      _ ≤ r * Fintype.card (Address I) := Nat.mul_le_mul_left _ hp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hc.rank)
  have ht : (4:ℝ) ≤ rate b ell q ps.length := by
    exact_mod_cast rate_four hc.half hc.modulus q ps.length
  calc
    _ ≤ (e:ℝ)*r*Fintype.card (Address I) := by exact_mod_cast hw
    _ ≤ 4*target e r (Fintype.card (Address I)) H α h :=
      unit_target hc.nonneg hc.upper hc.height hh _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (target_nonneg ..)

end BSV2.Row


