import BSV2.APRAverage
import BSV2.APRSharpRoom
import BSV2.LunaSectionAPRTail
import BSV2.LunaRateAPRDivisorsSparse

/-! Select a squarefree modulus with exponentially many divisors and a small large-conductor tail. The supplied mean estimate is used only in this selection. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

theorem locate_tail (hm : MeanBound) :
    ∀ᶠ t : ℕ in atTop, ∃ D : ℕ, Squarefree D ∧ D ≤ 2^span t ∧
      2^(2*t) ≤ D.divisors.card ∧
      tailBill (2^height t) (cutoff t) D ≤ ((2^height t:ℕ):ℝ)/32 := by
  filter_upwards [large_modulus,tail_sum_bound hm] with t hW hb
  obtain ⟨W,hs,hw,hc,hp⟩ := hW
  have hw0 := Nat.pos_of_ne_zero hs.ne_zero
  have he := hb W hw0 hw (fun _ h => sparse_multiples hs hp h)
  obtain ⟨D,hD,hq,he'⟩ := tail_extract hw0 hc (fun _ h => complement_card hs h) he
  have hd := Nat.dvd_of_mem_divisors hD
  exact ⟨D,hs.squarefree_of_dvd hd,(Nat.le_of_dvd hw0 hd).trans hw,hq,he'⟩

theorem lower_count (hm : MeanBound) :
    ∀ᶠ t : ℕ in atTop, ∀ H : ℕ, H ≤ 2^t → ∃ D : ℕ, Squarefree D ∧ D ≤ 2^span t ∧
      8*height t*(4*H)*(height t+1) < D.divisors.card ∧
      tailBill (2^height t) (cutoff t) D ≤ ((2^height t:ℕ):ℝ)/32 := by
  filter_upwards [locate_tail hm,sharp_room] with t h ht
  obtain ⟨D,hs,hd,hc,he⟩ := h
  exact fun _ hh => ⟨D,hs,hd,(sharp_counting ht.1 ht.2.2.2 hh).trans_le hc,he⟩

end

end BSV2.Primes
