import BSV2.Radix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A shorter dirty-workspace construction for §4 on odd axes.
Completing the square works over an arbitrary ring with the stipulated
principal roots. We derive invertibility of the Gauss factor algebraically. -/
namespace BSV2.Phase
open Finset Matrix
variable {E : Type} [CommRing E] {n a b k : ℕ}
variable (F : Phase E n)

def forwardMatrix : Matrix (Fin n) (Fin n) E := Matrix.of (fun i j => F.χ i.val j.val)
def backwardMatrix : Matrix (Fin n) (Fin n) E := Matrix.of (fun i j => F.inv * F.rev j.val i.val)

theorem inverse_product : F.backwardMatrix * F.forwardMatrix = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [backwardMatrix,forwardMatrix,Matrix.of_apply,mul_assoc,← mul_sum]
  exact F.orth_fin i j

theorem product_inverse : F.forwardMatrix * F.backwardMatrix = 1 :=
  mul_eq_one_comm.mp F.inverse_product

def chirp (x : ℕ) := F.root ^ ((n/2+1)*(x*x))
def gauss := ∑ x : Fin n, F.chirp x.val

theorem square_odd (ho : n%2=1) (a b : ℕ) :
    F.chirp (a+b) = F.chirp a * F.chirp b * F.χ a b := by
  have hh : (n/2+1)*2 = n+1 := by omega
  have he : (n/2+1)*((a+b)*(a+b)) = (n/2+1)*(a*a) + (n/2+1)*(b*b) + a*b + n*(a*b) := by
    have ht := congrArg (· * (a*b)) hh
    nlinarith only [ht]
  rw [chirp,he,pow_add,pow_mul F.root n,F.periodic,one_pow,mul_one,pow_add,pow_add]
  rfl

theorem chirp_mod (a : ℕ) : F.chirp (a%n) = F.chirp a := by
  have h : F.chirp a = F.χ a ((n/2+1)*a) := by
    rw [chirp,χ]; congr 1; ring
  have h₁ (x : ℕ) : F.chirp x = F.χ x ((n/2+1)*x) := by
    rw [chirp,χ]; congr 1; ring
  rw [h₁,h,F.χ_swap, F.χ_mod, F.χ_swap]
  rw [χ,χ, ← mul_assoc, ← mul_assoc,pow_mul F.root (a*(n/2+1)),pow_mul F.root (a*(n/2+1))]
  have hp : (F.root^(a*(n/2+1)))^n=1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul,F.periodic,one_pow]
  exact (Short.power_mod hp a).symm

theorem chirp_neg (ha : a < n) : F.chirp (n-a) = F.chirp a := by
  have he : (n-a)*(n-a) + n*(2*a) = a*a + n*n := by
    have ht : n-a + a = n := Nat.sub_add_cancel ha.le
    have hs := congrArg (fun v => v*v) ht
    have h1 := congrArg (fun v => v*a) ht
    nlinarith only [hs, h1]
  have hq (x y : ℕ) :
      F.root ^ ((n/2+1)*(x+n*y)) = F.root^((n/2+1)*x) := by
    rw [Nat.mul_add,pow_add,Nat.mul_left_comm (n/2+1) n, pow_mul F.root n,
      F.periodic,one_pow,mul_one]
  unfold chirp
  rw [← hq _ (2*a),he,hq]

theorem shear_term (ho : n%2=1) {a : ℕ} (ha : a < n) (j k : ℕ) :
    F.chirp a * F.rev j a * F.chirp j * F.χ j k * F.chirp k =
    F.chirp (j+(n-a+k))*F.χ a k := by
  rw [F.square_odd ho j,F.square_odd ho (n-a),F.chirp_neg ha,F.χ_add]
  change _ * F.χ j (n-a) * _ * _ * _ = _
  have he : F.χ (n-a) k * F.χ a k = 1 := by
    rw [F.χ_swap (n-a) k,F.χ_swap a k,← F.χ_add, Nat.sub_add_cancel ha.le,F.χ_period]
  calc
    _ = (F.chirp a*F.χ j (n-a)*F.chirp j*F.χ j k*F.chirp k) * (F.χ (n-a) k * F.χ a k) :=
      by rw [he,mul_one]
    _ = _ := by ac_rfl

theorem translate (b : ℕ) : (∑ j : Fin n, F.chirp (j.val+b)) = F.gauss := by
  let _ : NeZero n := ⟨F.pos.ne'⟩
  let t : Fin n := ⟨b%n,Nat.mod_lt b F.pos⟩
  have eq (j : Fin n) : F.chirp (j.val+b) = F.chirp ((Equiv.addRight t j).val) := by
    change _ = F.chirp ((j.val+b%n)%n)
    rw [Nat.add_mod_mod,F.chirp_mod]
  rw [sum_congr rfl (fun j _ => eq j)]
  exact Equiv.sum_comp (Equiv.addRight t) (fun j => F.chirp j.val)

end BSV2.Phase

