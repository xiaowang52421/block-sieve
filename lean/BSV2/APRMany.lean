import BSV2.APRLocate
import BSV2.LunaMovesAPRPairRich
import BSV2.LunaEdgesAPRSmall

/-! Logarithmically short supply from sparse primitive-twist means. All character losses for one selected squarefree subproduct are charged before any complementary pair is chosen. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

open Supply

theorem many_short {u : ℕ} (h : 0 < t) (hD : D ≤ 2^span t)
    (hr : PairRich D (2^height t))
    (hc : 8*height t*(4*u)*(height t+1) < D.divisors.card) (hd : 0 < D) :
    ∃ L : ℕ, 0 < L ∧ 2^(4*u) < allPrimes L ∧ L+1 ≤ 2^(14*span t) := by
  obtain ⟨k,hk,hp⟩ := many_primes (X:=2^height t) (h:=height t) rfl hr hc
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  refine ⟨k*D,Nat.mul_pos hk₁ hd,hp,?_⟩
  have he := Nat.mul_le_mul hk₂ hD
  rw [← pow_add] at he
  have hs := span_lower t
  have hq : height t + span t + 1 ≤ 14*span t := by unfold height; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0<2) hq)
  rw [pow_succ]
  have hi : 0 < 2^(height t + span t) := by positivity
  omega

theorem short_supply_of_overrun (hm : MeanBound) (he : OneSided)
    (hu : ∀ D X b : ℕ, X=2^(2*b) → 7≤X → 128*D*(2*b) ≤ 2^b → 0<D →
      overrun X D ≤ (∑ c ∈ D.divisors, bill X c) + (X:ℝ)/16) :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℕ, 0<L ∧ n.sqrt^4 < allPrimes L ∧
      L+1 ≤ 2^(14*span (ell n)) := by
  filter_upwards [ell_to_top.eventually (lower_count hm),ell_to_top.eventually (small_bill he),
    ell_to_top.eventually sharp_room] with n hc hh hr
  obtain ⟨D,hs,hD,hc,ht⟩ := hc (H n) (height_lt n).le
  let t := ell n
  let X := 2^height t
  let b := 6*span t
  have hX : X = 2^(2*b) := by unfold X b height; rw [← mul_assoc,show (2:ℕ)*6=12 by decide]
  have hd := Nat.pos_of_ne_zero hs.ne_zero
  have hw : 128*D*(2*b) ≤ 2^b := by
    rw [show 2*b=height t by unfold b height; rw [← mul_assoc,show (2:ℕ)*6=12 by decide]]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD)).trans hr.2.2.1
  have ha := hu D X b hX hr.2.1 hw hd
  rw [bill_split D X (cutoff t)] at ha
  have ho : overrun X D ≤ (X:ℝ)/8 := by linarith only [ha,hh D,ht]
  have hp := pair_rich_of_overrun hX hr.2.1 hw hs ho
  obtain ⟨L,hL,hl,hu'⟩ := many_short (ell_pos n) hD hp hc hd
  refine ⟨L,hL,lt_of_le_of_lt ?_ hl,hu'⟩
  rw [mul_comm 4,pow_mul]
  exact Nat.pow_le_pow_left (Boundary.power_height (m:=n.sqrt) rfl).le 4

end

end BSV2.Primes
