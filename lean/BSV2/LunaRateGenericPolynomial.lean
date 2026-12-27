import BSV2.LunaRateGenericRun
import BSV2.AppendixScaleFactoryAllowance

/-! A concrete polynomial envelope for a general portion. The word length
of the extension is controlled through its bit bound, not by treating the
extension rank as a power of the height. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open RAM RAM.Planes Tensor SparseCount Gen.Emit

def genericEnvelopeSize (b H U n : ℕ) :=
  100000 + BSV2.Appendix.Product.Machine.Scale.Axis.buildRate b + 2*H + U + 2*n + 1

theorem generic_envelope {b G F N U n height : ℕ} (hG : G ≤ 2*height) (hF : F ≤ N) (hN : 0 < N) (hU : 0 < U) :
    Envelope b G F N U (2*n) (genericEnvelopeSize b height U n) := by
  unfold genericEnvelopeSize
  exact ⟨by omega,by omega,by omega,hF,hN,hU,by omega,by omega⟩

variable {b B L l a G F U n k R D j m c : ℕ} {α : ℝ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {E : Type} {P : Bank.Plan b}

theorem generic_exactTime_polynomial (mode : Slice) (w : ∀ i, I i → ℤ)
    (h : Slice.Bounds P B L l a G F (Grid.total I) U n k R D j (ell m))
    (hG : G ≤ 2*H m) (hU : U ≤ 2^(7*ell m^3)) (hprice : price b ≤ ell m)
    (hticks : 2*n ≤ ell m^c) (hp : Bank.Paid P (ell m^2) α) (hα : 0 ≤ α)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    (mode.exactTime P A w a F U n k D j (ell m) : ℝ) ≤
      2*(Grid.total I:ℝ)*(genericEnvelopeSize b (H m) U n:ℝ)^37 +
        53*(k:ℝ)*U*(Grid.total I) +
        77*(k:ℝ)*U*(mode.sites w (chunk G D j) (ell m)).card*
          (((ell m):ℝ)^(c+97)*(((mode.axes (chunk G D j)).card:ℝ)+1)^α) := by
  have hc := (max_le_iff.mp (layer_allowance (b:=b) hU hprice hticks)).2
  exact generic_exactTime_bound mode w h (generic_envelope hG h.stride h.size h.order)
    hp hα (BSV2.Cost.ell_pos m) hc A

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

