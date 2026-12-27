import BSV2.LunaSpaceScalar
import BSV2.Monic

/-! Bounded-rank power bases over a prime-power residue ring. -/
namespace BSV2.Tensor
open Polynomial
variable {p ν h e : ℕ} [hp : Fact p.Prime] {E : Type} [CommRing E]
  [Algebra (ZMod (p^ν)) E]

theorem cheapScale_primePower (B : PowerVec (ZMod (p^ν)) E e) (hν : 0<ν)
    (he : 0<e) (hh : 16000≤h) (hb : e≤2^(7*h^3)) : CheapScale B (h^133) := by
  cases ν with
  | zero => omega
  | succ d =>
    let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
    exact cheapScale_of_degree B he hh hb
      (show Supply.base p=2 ∨ Supply.base p=3 by unfold Supply.base; split <;> simp)
      ((ZMod.isUnit_iff_coprime _ _).2 ((Supply.base_coprime hp.out).symm.pow_right _))

end BSV2.Tensor
