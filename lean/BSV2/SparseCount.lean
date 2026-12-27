import BSV2.SparseCountGenerate
import BSV2.Growth

/-!
Public Section 3 interface. All lower cutoff conditions that depend only
on the fixed parameters eventually hold at the original input height.
-/
namespace BSV2.SparseCount
open Filter
variable {ell H D d K : ℕ}

theorem large_of_bounds (he : 1 ≤ ell) (hD : D ≤ ell^d)
    (h1 : 16384*ell^(2*d+2) ≤ H) (h2 : (2*(9*K+1))^2*ell^6 ≤ H) :
    Large H ell D K := by
  have hp := Nat.one_le_pow d ell he
  constructor
  · calc
      _ ≤ (64*(2*ell^d)*ell)^2 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) _
      _ = 16384*ell^(2*d+2) := by rw [pow_add,mul_comm 2 d,pow_mul]; ring
      _ ≤ _ := h1
  · exact (by ring : (2*(9*K+1)*ell^3)^2 = (2*(9*K+1))^2*ell^6).le.trans h2

theorem large_eventually (d K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ D ≤ BSV2.ell n^d, Large (BSV2.H n) (BSV2.ell n) D K := by
  filter_upwards [Cost.ell_absorb_nat 16384 (2*d+2),
    Cost.ell_absorb_nat ((2*(9*K+1))^2) 6] with n h1 h2 D hD
  exact large_of_bounds (Cost.ell_pos n) hD h1 h2

theorem guards_eventually (b p d K : ℕ) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ BSV2.ell n ∧ Boundary.slotBits b ≤ BSV2.ell n ∧
      BSV2.ell n ≤ BSV2.H n ∧ p ≤ BSV2.H n ∧ 2048 ≤ BSV2.H n ∧
      ∀ D ≤ BSV2.ell n^d, Large (BSV2.H n) (BSV2.ell n) D K := by
  filter_upwards [Cost.ell_to_top.eventually (eventually_ge_atTop 2),
    Cost.ell_to_top.eventually (eventually_ge_atTop (Boundary.slotBits b)),
    Cost.H_to_top.eventually (eventually_ge_atTop p),
    Cost.H_to_top.eventually (eventually_ge_atTop 2048),
    Cost.ell_absorb_nat 1 1,large_eventually d K] with n he hb hp hH ht hl
  rw [one_mul,pow_one] at ht
  exact ⟨he,hb,ht,hp,hH,hl⟩

theorem fits_eventually (b p d K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {G e r L h q k a : ℕ} {I : Fin G → Type}
      [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      {α : ℝ} {F f : ℕ → ℕ → ℕ},
      Bounds G (BSV2.H n) (BSV2.ell n) e r b p q α F f →
      ∀ ps : List (Layer I), (∀ P ∈ ps, P.Valid) → ps.length ≤ BSV2.ell n^d →
      h ≤ BSV2.H n → e ≤ 2^(7*BSV2.ell n^3) → L+1 ≤ 2^(BSV2.ell n^3) →
      ∀ S : Finset (Address I), S.card*2^h ≤ Fintype.card (Address I) → exponent q d ≤ k →
      ((transform F f ps S (BSV2.H n) (BSV2.ell n) h e L r b p q K:ℝ)*BSV2.H n ≤
        (((k+1)*BSV2.ell n^k:ℕ):ℝ)*e*r*Fintype.card (Address I)*Cost.profile (BSV2.H n) α h) ∧
      (generation F f ps (BSV2.H n) (BSV2.ell n) (b0 h ps.length (BSV2.ell n)) e L p q a ≤
        Fintype.card (Address I)*(localSize (BSV2.H n) e L)^(generationExponent q d a)) := by
  filter_upwards [guards_eventually b p d K] with n hn
  obtain ⟨_,hb,he,hp,hH,hl⟩ := hn
  intro G e r L h q k a I hfin hdec α F f hc ps hw hD hh hr hL S hS hk
  exact ⟨transform_le hc hw hh (hl _ hD) hr hL S hS hb hD hk,
    generation_le hc he hp hH hw hD _ _ _⟩

end BSV2.SparseCount
