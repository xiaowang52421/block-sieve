import BSV2.Growth

/-! Uniform dimensional estimates for the chosen prefix. These inequalities
hold for every layout returned by the parameter construction. -/
namespace BSV2.Cost
open Supply Filter
variable {b d p n L S : ℕ}

/-- A deliberately loose consequence of the prime-product estimate in §4. -/
def Smooth (n L : ℕ) : Prop := 0 < L ∧ n.sqrt^4 < allPrimes L ∧ L+1 ≤ 2^(ell n^3)

/-- Isolates the only external prime supply assertion. -/
def PrimeSupply : Prop := ∀ᶠ n : ℕ in atTop, ∃ L, Smooth n L

def Resolution (n S : ℕ) : Prop := 32 ≤ S ∧ S ≤ n.sqrt ∧ n.sqrt ≤ H n * S

theorem ell_power (n : ℕ) {i j : ℕ} (h : i ≤ j) : ell n^i ≤ ell n^j :=
  Nat.pow_le_pow_right (ell_pos n) h

theorem ell_linear (n : ℕ) {j : ℕ} (h : 1 ≤ j) : ell n ≤ ell n^j := by
  simpa using ell_power n h

theorem rank_cap (hs : Smooth n L) : 18*(L+1)^2 ≤ 2^(7*ell n^3) := by
  have h := Nat.mul_le_mul (show 18 ≤ 2^5 by decide) (Nat.pow_le_pow_left hs.2.2 2)
  rw [← pow_mul,← pow_add] at h
  have hp := Nat.pow_pos (n:=3) (ell_pos n)
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem budget_ready :
    ∀ᶠ n : ℕ in atTop, ∀ S L, Resolution n S → Smooth n L →
      padding n * (18*(L+1)^2) ≤ S := by
  filter_upwards [short_absorb 9 8] with n hn
  intro S L hs hl
  apply Nat.le_of_mul_le_mul_left _ (H_pos n)
  refine le_trans ?_ (hn.trans hs.2.2)
  have h := Nat.mul_le_mul (height_lt n).le (Nat.mul_le_mul_left (padding n) (rank_cap hl))
  unfold padding at h
  rw [← pow_add, ← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (by have := ell_power n (show 3 ≤ 8 by decide); have := ell_linear n (show 1 ≤ 8 by decide); omega))

section Dimensions
variable (D : Design p d n L S)

/-- Sizes entering the per-address and short global generation costs. -/
def perAddress := H n * D.layout.e * (L+1)
def shortSize := perAddress D * D.layout.r

theorem perAddress_le (hl : Smooth n L) : perAddress D ≤ 2^(9*ell n^3) := by
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul (height_lt n).le (D.small_rank.trans (rank_cap hl))) hl.2.2
  rw [← pow_add,← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (by have := ell_linear n (show 1 ≤ 3 by decide); omega))

theorem rows_le (hl : Smooth n L) : D.layout.r ≤ 2^(8*ell n^8) := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_right (padding n) (show 33 ≤ 2^6 by decide)) hl.2.2
  unfold padding at h
  rw [← pow_add,← pow_add] at h
  have h1 := Nat.pow_pos (n:=8) (ell_pos n)
  have h2 := ell_power n (show 3 ≤ 8 by decide)
  exact D.fewRows.trans (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem shortSize_le (hl : Smooth n L) : shortSize D ≤ 2^(17*ell n^8) := by
  have h := Nat.mul_le_mul (perAddress_le D hl) (rows_le D hl)
  rw [← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (by have := ell_power n (show 3 ≤ 8 by decide); omega))

theorem close_to_size (hs : Resolution n S) (hl : Smooth n L) :
    n.sqrt < 2^(10*ell n^8)*D.layout.N := by
  calc
    _ ≤ H n * S := hs.2.2
    _ < H n * (padding n*D.layout.e*D.layout.N*(L+1)) :=
      Nat.mul_lt_mul_of_pos_left D.close (H_pos n)
    _ = padding n * perAddress D * D.layout.N := by unfold perAddress; ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      have h := Nat.mul_le_mul_left (padding n) (perAddress_le D hl)
      unfold padding at h
      rw [← pow_add] at h
      exact h.trans (Nat.pow_le_pow_right (by decide)
        (by have := ell_power n (show 3 ≤ 8 by decide); omega))

theorem gap_le (hs : Resolution n S) (hl : Smooth n L) :
    layerGap (H n) D.layout.N ≤ 16*ell n^8 := by
  have h1 := close_to_size D hs hl
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) D.layout.N
  have h3 := h1.trans_le (Nat.mul_le_mul_left _ h2.le)
  rw [← pow_add] at h3
  have hm := hs.1.trans hs.2.1
  have h4 := Nat.log_lt_of_lt_pow (show n.sqrt ≠ 0 by omega) h3
  have hp := Nat.pow_pos (n:=8) (ell_pos n)
  unfold H layerGap
  omega

theorem row_room {C : ℕ} (hc : 9*C ≤ ell n) (hl : Smooth n L) :
    perAddress D ^ C ≤ padding n := by
  have h := Nat.pow_le_pow_left (perAddress_le D hl) C
  rw [← pow_mul] at h
  apply h.trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  calc
    _ = 9*C * ell n^3 := by ring
    _ ≤ ell n * ell n^3 := Nat.mul_le_mul_right _ hc
    _ = ell n^4 := by ring
    _ ≤ _ := ell_power n (by decide)

theorem generate_at_addresses {C : ℕ} (hc : 9*C ≤ ell n) (hl : Smooth n L) :
    D.layout.N * perAddress D ^ C ≤ S := by
  calc
    _ ≤ D.layout.N * padding n := Nat.mul_le_mul_left _ (row_room D hc hl)
    _ ≤ padding n * D.layout.e * D.layout.N := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ D.layout.rankPos)
    _ ≤ S := D.padOK

end Dimensions

theorem generation_ready (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p d L S (D : Design p d n L S), Smooth n L →
      D.layout.N * perAddress D ^ C ≤ S ∧ shortSize D ^ C ≤ n.sqrt := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop (9*C)),
    short_absorb (17*C) 8] with n h1 h2
  intro p d L S D hl
  refine ⟨generate_at_addresses D h1 hl,?_⟩
  apply (Nat.pow_le_pow_left (shortSize_le D hl) C).trans
  rw [← pow_mul, show 17*ell n^8*C = 17*C*ell n^8 by ring]
  exact h2

theorem enough_frequencies (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p d L S (D : Design p d n L S), Resolution n S → Smooth n L →
      2^(C*ell n^8) ≤ D.layout.N := by
  filter_upwards [short_absorb (10+C) 8] with n h
  intro p d L S D hs hl
  have ht := h.trans_lt (close_to_size D hs hl)
  rw [Nat.add_mul,pow_add] at ht
  exact (Nat.lt_of_mul_lt_mul_left ht).le

theorem smooth_design (hb : 2 ≤ b) (hpr : PrimeSupply) :
    ∀ᶠ n : ℕ in atTop, ∃ L, Smooth n L ∧ ∀ S, Resolution n S → Nonempty (DesignFamily b n L S) := by
  filter_upwards [hpr,budget_ready, sqrt_to_top.eventually (eventually_ge_atTop (6*b))]
    with n h hn hm
  obtain ⟨L,hl⟩ := h
  exact ⟨L,hl,fun S hs => family_nonempty hb hm hs.2.1 hl.1 hl.2.1 (hn _ _ hs hl)⟩

end BSV2.Cost

