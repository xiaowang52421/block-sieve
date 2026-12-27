import BSV2.AppendixScaleFactoryMain

/-! Allocate the mainline array immediately after the staging image.
Both complete grids fit the same word width as the compact kernel. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open RAM Gen.Emit Cost
variable {b G F N U n k X a R p r S₀ m₀ : ℕ}

def siteBase (w : Board) (N U R k : ℕ) := w.stop N U R + k*(U*N)

theorem Small.site_room (hs : Small b G F N U n X m₀ S₀ r)
    (hl : Bank.Large m₀ S₀) (ha : a≤(m₀+2)^p) (hk : k≤(m₀+2)^p) (hr : R≤S₀) :
    let w := board a G F N U n k
    w.stop N U R+k*(U*N)≤siteBase w N U R k ∧
    siteBase w N U R k+k*(U*N)≤2^RAM.wordBits m₀ (p+2)-1 := by
  refine ⟨le_rfl, ?_⟩
  dsimp only [siteBase]
  have h₀ := hs.envelope.storage (a:=a) (k:=k) (R:=R)
  have h₁ := hs.memory.trans hl.S_le
  have h₂ := Nat.mul_le_mul hk (hs.data.trans hl.S_le)
  have h₃ := hr.trans hl.S_le
  have h₄ : 1≤(m₀+2)^p := Nat.one_le_pow _ _ (by omega)
  have h₅ : a+3*(k*(U*N))+R+N*X^4≤(m₀+2)^(p+2) := by
    rw [pow_add]
    have h₆ := Nat.mul_le_mul_left ((m₀+2)^p)
      (show 1+5*m₀≤(m₀+2)^2 by nlinarith [Nat.le_self_pow (by decide : 2≠0) m₀])
    have h₇ := Nat.le_mul_of_pos_left m₀ h₄
    nlinarith only [h₁,h₂,h₃,h₆,h₇,ha]
  apply Nat.le_sub_one_of_lt
  exact lt_of_le_of_lt (by omega : _≤(m₀+2)^(p+2)) (word_fits m₀ (by omega : 0<p+2))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
