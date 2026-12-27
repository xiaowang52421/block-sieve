import BSV2.ShortMultiply
import BSV2.Reduction
import BSV2.Monomial
import BSV2.Supply

/-! Uniform cost of scaling coordinates in any bounded-rank power basis. -/
namespace BSV2.Tensor
open BSV2.ShortCost
variable {R E : Type} [CommRing R] [Nontrivial R] [CommRing E] [Algebra R E]
  {e h l : ℕ}

theorem cheapScale_of_degree (B : PowerVec R E e) (he : 0<e) (hh : 16000≤h)
    (hb : e≤2^(7*h^3)) (hl : l=2 ∨ l=3) (hu : IsUnit (l:R)) :
    CheapScale B (h^133) := by
  have he2 : 2*e ≤ 2^(7*h^3+1) := by
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 2 hb).trans_eq (by ring)
  have hbit : bits (2*e) ≤ h^4 := by
    unfold bits
    have ht := Nat.log_mono_right (b:=2) he2
    rw [Nat.log_pow (by decide : 1<2)] at ht
    have hp : 1≤h^3 := Nat.pow_pos (by omega)
    calc
      _ ≤ 7*h^3+1+1 := Nat.add_le_add_right ht _
      _ ≤ 9*h^3 := by omega
      _ ≤ h*h^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hbit' : bits e ≤ h^4 := (bits_mono (by omega : e≤2*e)).trans hbit
  have hcoef : 2^32*16000 ≤ h^4 :=
    (by decide : (2:ℕ)^32*16000 ≤ 16000^4) |>.trans (Nat.pow_le_pow_left hh _)
  have hbili (u : ℕ) (hb : bits u ≤ h^4) :
      Bilinear (R:=R) (linearProduct u) (h^132*u) := by
    apply (Short.short_quasi hl hu u).mono
    calc
      _ ≤ h^4*u*(h^4)^32 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hcoef)
        (Nat.pow_le_pow_left hb _)
      _ = _ := by rw [show (132:ℕ)=4+4*32 by decide,pow_add,← pow_mul]; ring
  have hm := B.multiply_general he (hbili e hbit') (hbili (2*e) hbit)
  apply scale_of_bilinear B
  apply hm.mono
  calc
    _ = 5*(h^132*e)+2*e := by ring
    _ ≤ 7*(h^132*e) := by
      have ht : e ≤ h^132*e := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
      omega
    _ ≤ h^133*e := by
      rw [show h^133 = h^132*h from pow_succ h 132]
      calc
        _ ≤ h*(h^132*e) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring

end BSV2.Tensor
