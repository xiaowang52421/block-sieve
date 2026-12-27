import BSV2.BundleBounds

/-! Link the integer packet representation to the mixed-radix divisor
bijection and its exact coefficient theorem. -/
namespace BSV2.Bundle
open Finset Mixed BlockSieve.Digits ArithmeticFunction
variable {n b v d x y i j : ℕ}

def slot (n v d : ℕ) := step n * index (axes v) d + cardFactors d

theorem slot_mul (n v : ℕ) (hx : 0<x) (hy : 0<y) :
    slot n v (x*y) = slot n v x + slot n v y := by
  rw [slot,slot,slot,index_mul _ hx hy,cardFactors_mul hx.ne' hy.ne',Nat.mul_add]
  omega

theorem slot_value (n : ℕ) (hi : i < volume (axes v)) :
    slot n v (value (axes v) i) = code (step n) (axes v) i := by
  rw [slot,index_value (valid_axes v) hi,
    eval_degree _ _ additive (valid_axes v).generators (valid_axes v).bases _ hi]
  rfl

theorem divisor_value (hd : d ∈ v.divisors) :
    ∃ i, i < volume (axes v) ∧ value (axes v) i = d := by
  have hp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  rw [← image_divisors hp] at hd
  simpa only [mem_image,mem_range] using hd

theorem index_lt (hd : d ∈ v.divisors) : index (axes v) d < Boundary.tau v := by
  have hp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  obtain ⟨i,hi,rfl⟩ := divisor_value hd
  rw [index_value (valid_axes v) hi]
  rwa [volume_eq hp] at hi

theorem slot_lt (hm : 2*cardFactors v < step n) (hd : d ∈ v.divisors) :
    slot n v d < step n * Boundary.tau v := by
  have hp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  obtain ⟨i,hi,rfl⟩ := divisor_value hd
  rw [slot_value n hi,Boundary.tau,← volume_eq hp]
  exact code_lt (valid_axes v) (by rwa [number_eq hp]) hi

theorem slot_eq (hm : 2*cardFactors v < step n) (hx : x ∈ v.divisors)
    (hy : y ∈ v.divisors) (hd : d ∈ v.divisors) :
    slot n v x + slot n v y = slot n v d ↔ x*y=d := by
  have hp := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2
  obtain ⟨i,hi,rfl⟩ := divisor_value hx
  obtain ⟨j,hj,rfl⟩ := divisor_value hy
  obtain ⟨k,hk,rfl⟩ := divisor_value hd
  rw [slot_value n hi,slot_value n hj,slot_value n hk]
  exact code_iff (valid_axes v) (by rwa [number_eq hp]) hi hj hk

def weights (f : ℕ → ZMod b) (i : ℕ) := (f i).val

theorem coefficient_eq [NeZero b] (hm : 2*cardFactors v < step n)
    (hd : d ∈ v.divisors) (f g : ℕ → ZMod b) :
    (Radix.coefficient v.divisors (weights f) (weights g) (slot n v) (slot n v d) : ZMod b) =
      dirMul f g d := by
  rw [Radix.coefficient,sum_product,divisor_coeff f g hd]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_mul,Nat.cast_zero,weights,ZMod.natCast_zmod_val]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  simp only [slot_eq hm hx hy hd]

theorem regular_step {W : ℕ} (hv : v ∈ Boundary.regular n n.sqrt W (H n) (ell n)) :
    2*cardFactors v < step n := by
  have hm := Boundary.local_product_no_alias rfl hv
  rwa [Boundary.bigOmega_eq,← cardFactors_apply] at hm

end BSV2.Bundle
