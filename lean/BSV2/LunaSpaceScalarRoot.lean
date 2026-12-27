import BSV2.LunaSpaceScalarZMod

/-! The canonical power basis of a monic quotient has the same bound. -/
namespace BSV2.Tensor
open Polynomial

theorem cheapScale_adjoin {p ν h : ℕ} [hp : Fact p.Prime] (hν : 0<ν)
    (Q : (ZMod (p^ν))[X]) (hQ : Q.Monic) (he : 0<Q.natDegree)
    (hh : 16000≤h) (hb : Q.natDegree≤2^(7*h^3)) :
    letI : Fact (1<p^ν) := ⟨Nat.one_lt_pow hν.ne' hp.out.one_lt⟩
    CheapScale (PowerVec.ofBasis (AdjoinRoot.powerBasis' hQ)) (h^133) := by
  exact cheapScale_primePower _ hν
    (by simpa only [AdjoinRoot.powerBasis'_dim] using he) hh
    (by simpa only [AdjoinRoot.powerBasis'_dim] using hb)

end BSV2.Tensor
