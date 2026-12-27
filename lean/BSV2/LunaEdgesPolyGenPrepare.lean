import BSV2.AppendixProductLift
import BSV2.AppendixProductReciprocal
import BSV2.Monic

/-! Physical preparation of the reciprocal coefficients of a fixed monic
    polynomial over the word ring. The input table contains its low
    coefficients, and the leading coefficient is known to be one. -/
namespace BSV2.Appendix.Product.Machine
open RAM RAM.Expr RAM.Planes
open Polynomial

theorem polyFixed_inverse_time_bound (u : ℕ) : inverseTime u ≤ 51*(u+1)^2 := by
  unfold inverseTime
  nlinarith [Nat.zero_le u]

theorem polyFixed_inverse_preparation {b B U a d : ℕ} [NeZero b] {m : Mem}
    (s : Mem) (F : Polynomial (ZMod b)) (hm : F.Monic) (hd : F.natDegree=U)
    (hb : ModFits b B) (hx : Raw m d (Monic.forward F U)) (ha : d+U≤a)
    (hh : a+U≤B) :
    ∃ v, Cmd.Runs m (frame s [U,d,a]) B (inverseTime U) v (inverseSeries b) ∧
      Keeps a U m v ∧ Tables v a d U F ∧
      Poly.reciprocal F * (F.reverse : PowerSeries (ZMod b)) = 1 := by
  obtain ⟨v,hv,hk,ht⟩ := prepare s hb hx ha hh hd
  exact ⟨v,hv,hk,ht,Poly.reciprocal_inverse hm⟩

end BSV2.Appendix.Product.Machine


