import BSV2.RAMVanderPlan

/-! A common polynomial bound for the complete charge in both directions, including preparation and contraction. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine Coding.Chirp
variable {b L M u k s : ℕ}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E] (B : PowerVec (ZMod b) E u) (t : E)

def slope (b : ℕ) :=
  2*4^3+2*4^3 + 2*4^3*Appendix.Product.Machine.coefficient b*4^32 + 4*(4^3+1)

theorem estimate {P : Plan b} {e : ℕ} (he : 1≤e) (ht : P.tags ≤ 4^3*e^3)
    (hp : P.terms ≤ 4^3*e^3) (ho : P.outputs≤s*(4*e)) (hw : P.span=s)
    (hb : ShortCost.bits (2*s) ≤ 4*e) :
    P.fee M ≤ slope b * (s*M*e^35) := by
  have h₁ : P.chunk M ≤ (2*4^3)*(s*M*e^35) := by
    unfold Plan.chunk Plan.size Plan.width
    rw [hw]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right M (ht.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (by decide : 3≤35)))))).trans_eq (by ring)
  have h₂ : P.bill M ≤ (2*4^3*Appendix.Product.Machine.coefficient b*4^32)*(s*M*e^35) := by
    unfold Plan.bill Plan.size Plan.width
    rw [hw]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right M ht)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 32))).trans_eq (by ring)
  have h₃ : P.outputs*M*(P.terms+1) ≤ 4*(4^3+1)*(s*M*e^35) := by
    have ht' : P.terms+1≤(4^3+1)*e^34 := by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add (hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (by decide))))
        (Nat.one_le_pow _ _ he)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_right _ ho) ht').trans_eq (by ring)
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₁) h₂) h₃).trans_eq
    (by unfold slope; ring)

end BSV2.RAM.Hankel
