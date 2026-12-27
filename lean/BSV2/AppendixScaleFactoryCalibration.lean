import BSV2.AppendixScaleFactoryAdaptive

/-! Concrete design parameters and the same clock as the axis compiler.
The arithmetic form below is definitionally 186 * RAM.Gen.tickCount m. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter
variable {b G F N U n k X a R L p r m S d t : ℕ}

def axisTicks (m : ℕ) := 186*(1920*(ell m^3+1)+489)

theorem axisTicks_le : ∀ᶠ m in atTop, 2*axisTicks m≤ell m^4 := by
  filter_upwards [ell_to_top.eventually (eventually_ge_atTop 2000000)] with m he
  have hp : 1≤ell m^3 := Nat.pow_pos (ell_pos m)
  unfold axisTicks
  calc
    _ ≤ 2*(186*(1920*(2*ell m^3)+489*ell m^3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_left _ (by omega)) (Nat.le_mul_of_pos_right _ hp)))
    _ = (2*(186*(1920*2+489)))*ell m^3 := by ring
    _ ≤ ell m*ell m^3 := Nat.mul_le_mul_right _ ((by decide : 2*(186*(1920*2+489))≤2000000).trans he)
    _ = _ := (pow_succ' _ 3).symm

structure Dimensions (m S G F N U n d : ℕ) : Prop where
  axes : G≤2*H m
  grid : N≤Bank.limit (ell m) S
  positive : 0<N
  stride : F≤N
  degree : U≤2^(7*ell m^3)
  order : 0<U
  ticks : 2*n≤ell m^d

theorem design_dimensions {u e : ℕ} (D : Supply.Design u e m L S) (hs : Smooth m L)
    (hg : G≤2*H m) (hf : F≤D.layout.N) (ht : 2*n≤ell m^d) :
    Dimensions m S G F D.layout.N D.layout.e n d :=
  ⟨hg,Bank.design_limit D,D.layout.periodPos,hf,D.small_rank.trans (rank_cap hs),D.layout.rankPos,ht⟩

namespace Provider
variable {f : Provider b} {c : ℕ}

structure Calibrated (f : Provider b) (m S c p r d G F N U n : ℕ) : Prop where
  bank : f.Prepared m S c p (r+1)
  grid : N≤Bank.limit (ell m) S
  small : Small b G F N U (2*n) (spanAt m) m S (r+2)
  cost : max 112 ((2*n)*adjustedRate b U (ell m^2))≤ell m^(d+97)

theorem Valid.calibrate (hv : f.Valid) (c r d : ℕ) :
    ∀ᶠ m in atTop, ∀ S, Resolution m S → ∀ p, f.power c≤p →
      ∀ G F N U n, Dimensions m S G F N U n d → f.Calibrated m S c p r d G F N U n := by
  filter_upwards [hv c (r+1),span_small b d (r+2),
    ell_to_top.eventually (eventually_ge_atTop (price b))] with m hb hs he
  intro S hr p hp G F N U n hx
  exact ⟨hb S hr p hp,hx.grid,
    hs S hr G hx.axes N hx.grid hx.positive F hx.stride U hx.degree hx.order _ hx.ticks,
    layer_allowance hx.degree he hx.ticks⟩

theorem Valid.for_design (hv : f.Valid) (c r : ℕ) :
    ∀ᶠ m in atTop, ∀ S, Resolution m S → ∀ p, f.power c≤p →
      ∀ u e L, Smooth m L → ∀ D : Supply.Design u e m L S,
      ∀ G ≤ 2*H m, ∀ F ≤ D.layout.N,
        f.Calibrated m S c p r 4 G F D.layout.N D.layout.e (axisTicks m) := by
  filter_upwards [hv.calibrate c r 4,axisTicks_le] with m hc ht
  intro S hs p hp u e L hl D G hg F hf
  exact hc S hs p hp _ _ _ _ _ (design_dimensions D hl hg hf ht)

end Provider

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

