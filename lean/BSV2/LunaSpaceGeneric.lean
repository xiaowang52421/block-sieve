import BSV2.AppendixScaleFactoryStorage
import BSV2.AppendixScaleFactorySliceBoard

/-! Uniform polynomial space bounds for the in-place slice. The exponent
is explicit in the fixed alphabet size and the exponent bounding the inputs. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit Cost Supply Filter

namespace GenericSpace

/-- A deliberately generous exponent, independent of the input size. -/
def q (b c : ℕ) := c+2*b+Axis.buildRate b+(b*b+2*b)+40

theorem height_pow (m : ℕ) : 2^(H m) ≤ (m+2)^2 := by
  have hh : H m ≤ Nat.log 2 (m+2)+1 := by
    exact Nat.add_le_add_right (Nat.log_mono_right
      ((Nat.sqrt_le_self m).trans (by omega : m≤m+2))) 1
  calc
    2^(H m) ≤ 2^(Nat.log 2 (m+2)+1) := Nat.pow_le_pow_right (by decide) hh
    _ = 2*2^(Nat.log 2 (m+2)) := by rw [pow_succ]; ring
    _ ≤ 2*(m+2) := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
    _ ≤ (m+2)^2 := by nlinarith

theorem height_le (m : ℕ) : H m ≤ m+2 := by
  have h := (Nat.log_le_self 2 m.sqrt).trans (Nat.sqrt_le_self m)
  unfold H
  omega

theorem need_of_envelope {b G F N U n k X a R L e : ℕ}
    (h : Envelope b G F N U n X) (he : e≤X)
    (hb : b*b+2*b≤X) (h32 : 2^32≤X) (hN : N≤X) (ha : a≤X) (hk : k≤X)
    (hr : R≤X) (hpow : 2^(b*L)≤X) :
    denseNeed a b L G F N U n k R e ≤ X^8 := by
  have hx : 2≤X := (by decide : 2≤2^32).trans h32
  have hx5 : X≤X^5 := Nat.le_self_pow (by decide) _
  have h3 : X^3≤X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hKN : k*(U*N)≤X^3 := by
    calc
      _ ≤ X*(X*X) := Nat.mul_le_mul hk (Nat.mul_le_mul h.rank hN)
      _ = X^3 := by ring
  have hNX : N*X^4≤X^5 := by
    calc
      _ ≤ X*X^4 := Nat.mul_le_mul_right _ hN
      _ = X^5 := by ring
  have hpeak : a+k+2*(k*(U*N))+R+N*X^4≤6*X^5 := by
    have h₁ := ha.trans hx5
    have h₂ := hk.trans hx5
    have h₃ := hKN.trans h3
    have h₄ := hr.trans hx5
    omega
  have hlast : 6*X^5≤X^8 := by
    have h6 : 6≤X^3 := (by decide : 6≤2^3).trans (Nat.pow_le_pow_left hx 3)
    calc
      _ ≤ X^3*X^5 := Nat.mul_le_mul_right _ h6
      _ = _ := by ring
  apply (h.need_bound (a:=a) (k:=k) (R:=R) (L:=L) he hb h32).trans
  exact max_le (hpow.trans (Nat.le_self_pow (by decide : 8≠0) _))
    (hpeak.trans hlast)

end GenericSpace
end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory

