import BSV2.AppendixScaleFactoryStorage

/-! Any fixed height power of preparation calls is absorbed by the
common padding, uniformly in the legal resolution. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r : ℕ}
variable {S₀ m₀ : ℕ}

structure Small (b G F N U n X m₀ S₀ r : ℕ) : Prop where
  envelope : Envelope b G F N U n X
  level : ell m₀≤X
  base : b*b+2*b≤X
  constant : 2^32≤X
  cheap : (setup b G N U n+116)*H m₀^r ≤ S₀
  memory : N*X^4≤S₀

theorem cheap_eventually (b p r : ℕ) :
    ∀ᶠ m₀ in atTop, ∀ S₀, Resolution m₀ S₀ →
      ∀ G ≤ 2*H m₀, ∀ N ≤ Bank.limit (ell m₀) S₀, 0<N →
      ∀ F ≤ N, ∀ U ≤ H m₀^p, 0<U → ∀ n ≤ H m₀^p,
        Small b G F N U n (H m₀^(p+2)) m₀ S₀ r := by
  filter_upwards [Bank.large_eventually,
    H_to_top.eventually (eventually_ge_atTop (100000+Axis.buildRate b+(b*b+2*b)+2^32)),
    ell_to_top.eventually (eventually_ge_atTop ((p+2)*37+r))] with m₀ hlarge hhigh hell
  intro S₀ hs G hg N hn hpos F hf U hu hu' n ht
  let X := H m₀^(p+2)
  have hl := hlarge S₀ hs
  have h₁ : H m₀≤X := Nat.le_self_pow (by omega) _
  have h₂ : H m₀^p≤X := Nat.pow_le_pow_right (H_pos m₀) (by omega)
  have h₃ : H m₀^2≤X := Nat.pow_le_pow_right (H_pos m₀) (by omega)
  have h₄ : G+1≤X := by nlinarith only [hhigh,hg,h₃]
  have env : Envelope b G F N U n X :=
    ⟨by omega,by omega,h₄,hf,hpos,hu',hu.trans h₂,ht.trans h₂⟩
  have hpow : N*X^37≤Bank.limit (ell m₀) S₀ * H m₀^((p+2)*37) := by
    rw [pow_mul]
    exact Nat.mul_le_mul_right _ hn
  have all := Bank.absorb (a:=r) hpow hell
  have hsmall : N*X^4≤N*X^37 :=
    Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨env,hl.high.trans h₁,by omega,by omega,
    (Nat.mul_le_mul_right _ env.setup_bound).trans all,
    hsmall.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (H_pos m₀))).trans all)⟩

theorem Small.data (hs : Small b G F N U n X m₀ S₀ r) : U*N≤S₀ :=
  (Nat.mul_comm U N).le.trans ((Nat.mul_le_mul_left N
    (hs.envelope.rank.trans (Nat.le_self_pow (by decide) _))).trans hs.memory)

theorem Small.word [NeZero b] (hs : Small b G F N U n X m₀ S₀ r)
    (hl : Bank.Large m₀ S₀) (ha : a≤(m₀+2)^p) (hk : k≤(m₀+2)^p) (hr : R≤S₀)
    (hb : b≤p+2) (hL : L≤Boundary.lanes b (H m₀)) :
    denseNeed a b L G F N U n k R (ell m₀) ≤ 2^RAM.wordBits m₀ (p+2)-1 := by
  apply (hs.envelope.need_bound hs.level hs.base hs.constant).trans
  refine max_le (Grid.Clock.all_lanes hl.positive hb hL).fits ?_
  have h₁ := hs.memory.trans hl.S_le
  have h₂ := Nat.mul_le_mul hk (hs.data.trans hl.S_le)
  have h₃ := hr.trans hl.S_le
  have h₄ : 1≤(m₀+2)^p := Nat.one_le_pow _ _ (by omega)
  have h₅ : a+k+2*(k*(U*N))+R+N*X^4≤(m₀+2)^(p+2) := by
    rw [pow_add]
    have h₆ := Nat.mul_le_mul_left ((m₀+2)^p)
      (show 2+4*m₀≤(m₀+2)^2 by nlinarith)
    have h₇ := Nat.le_mul_of_pos_left m₀ h₄
    nlinarith only [h₁,h₂,h₃,h₆,h₇,ha,hk]
  exact Nat.le_sub_one_of_lt (h₅.trans_lt (word_fits m₀ (by omega : 0<p+2)))

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
