import BSV2.MixedRepair
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Fourier inversion over a ring with zero divisors. Only explicit units are cancelled. -/
namespace BSV2
open Finset

structure Phase (E : Type*) [CommRing E] (N : ℕ) where
  pos : 0 < N
  root : E
  inv : E
  periodic : root ^ N = 1
  sep : ∀ j, 0 < j → j < N → IsUnit (root ^ j - 1)
  scale : inv * (N:E) = 1

namespace Phase
variable {E : Type*} [CommRing E] {N i j k : ℕ} (F : Phase E N)

def χ (k i : ℕ) := F.root ^ (k*i)
def rev (k i : ℕ) := F.root ^ (k*(N-i))
def forward (x : ℕ → E) (k : ℕ) := ∑ i ∈ range N, F.χ k i * x i
def inverse (y : ℕ → E) (i : ℕ) := F.inv * ∑ k ∈ range N, F.rev k i * y k

theorem χ_swap (i j : ℕ) : F.χ i j = F.χ j i := by unfold χ; rw [Nat.mul_comm]

theorem χ_add (k i j : ℕ) : F.χ k (i+j) = F.χ k i * F.χ k j := by
  rw [χ,χ,χ,Nat.mul_add,pow_add]

theorem χ_period (k : ℕ) : F.χ k N = 1 := by
  rw [χ, Nat.mul_comm, pow_mul, F.periodic, one_pow]

theorem χ_mod (k i : ℕ) : F.χ k (i%N) = F.χ k i := by
  conv => rhs; rw [← Nat.mod_add_div i N, χ_add]
  have he (z : ℕ) : F.χ k (N*z) = 1 := by
    rw [χ, ← Nat.mul_assoc,pow_mul,show F.root ^ (k*N) = 1 from F.χ_period k, one_pow]
  rw [he, mul_one]

theorem rev_cancel (k : ℕ) (hi : i < N) : F.rev k i * F.χ k i = 1 := by
  change F.χ k (N-i) * _ = _
  rw [← F.χ_add, Nat.sub_add_cancel hi.le, F.χ_period]

theorem χ_sum_off (hj : 0 < j) (hl : j < N) : ∑ k ∈ range N, F.χ k j = 0 := by
  have he : ∀ k, F.χ k j = (F.root^j)^k := fun k => by
    rw [χ, Nat.mul_comm, pow_mul]
  simp only [he]
  apply (F.sep j hj hl).mul_right_cancel
  rw [geom_sum_mul, zero_mul, ← pow_mul, Nat.mul_comm, pow_mul,F.periodic,one_pow,sub_self]

theorem χ_sum (j : ℕ) :
    ∑ k ∈ range N, F.χ k j = if j%N = 0 then (N:E) else 0 := by
  rw [← sum_congr rfl (s₁ := range N) (fun k _ => F.χ_mod k j)]
  split
  next h => simp [h,χ]
  next h => exact F.χ_sum_off (Nat.pos_of_ne_zero h) (Nat.mod_lt j F.pos)

theorem orthogonal (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, F.rev k i * F.χ k j = if i=j then (N:E) else 0 := by
  have eqk (k : ℕ) : F.rev k i * F.χ k j = F.χ k (N-i+j) := (F.χ_add k _ j).symm
  simp only [eqk]
  rw [F.χ_sum]
  by_cases he : i ≤ j
  · rw [show N-i+j = N+(j-i) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | rfl | omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | rfl | omega

theorem point (a : E) (hi : i < N) (hj : j < N) :
    F.inverse (fun k => F.χ k j * a) i = if i=j then a else 0 := by
  unfold inverse
  simp only [← mul_assoc, ← sum_mul]
  rw [F.orthogonal hi hj]
  split
  · rw [F.scale, one_mul]
  · simp

theorem inverse_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → E) (i : ℕ) :
    F.inverse (fun k => ∑ a ∈ s, f a k) i = ∑ a ∈ s, F.inverse (f a) i := by
  unfold inverse
  simp only [mul_sum]
  rw [sum_comm]

theorem inverse_forward (x : ℕ → E) (hi : i < N) :
    F.inverse (F.forward x) i = x i := by
  unfold forward
  rw [F.inverse_sum (range N) (fun a k => F.χ k a * x a)]
  exact (sum_congr rfl (fun j hj => F.point (x j) hi (mem_range.mp hj))).trans
    (sum_ite_eq_of_mem _ _ x (mem_range.mpr hi))

theorem forward_inverse (x : ℕ → E) (hi : i < N) :
    F.forward (F.inverse x) i = x i := by
  unfold forward inverse
  simp only [mul_sum]
  rw [sum_comm]
  have hx := sum_ite_eq_of_mem (range N) i x (mem_range.mpr hi)
  refine Eq.trans ?_ hx
  apply sum_congr rfl
  intro k hk
  calc
    _ = F.inv * ((∑ j ∈ range N, F.rev j k * F.χ j i) * x k) := by
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have hr : F.rev k j = F.rev j k := by
        have h1 := F.rev_cancel k (mem_range.mp hj)
        have h2 := F.rev_cancel j (mem_range.mp hk)
        rw [F.χ_swap k j] at h1
        calc
          _ = F.rev k j * (F.rev j k * F.χ j k) := by rw [h2,mul_one]
          _ = (F.rev k j * F.χ j k) * F.rev j k := by ac_rfl
          _ = _ := by rw [h1,one_mul]
      rw [hr,F.χ_swap i j]
      ac_rfl
    _ = _ := by
      rw [F.orthogonal (mem_range.mp hk) hi]
      by_cases h : i = k
      · subst k
        rw [ite_eq_left rfl,ite_eq_left rfl,← mul_assoc,F.scale,one_mul]
      · simp [h,Ne.symm h]

def cyc (N : ℕ) (x y : ℕ → E) (i : ℕ) :=
  ∑ a ∈ range N, ∑ b ∈ range N, if (a+b)%N = i then x a*y b else 0

theorem convolution (x y : ℕ → E) (k : ℕ) :
    F.forward (cyc (N:=N) x y) k = F.forward x k * F.forward y k := by
  unfold forward cyc
  rw [sum_mul]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_ite_eq_of_mem _ _ (fun i => F.χ k i * (x a*y b)) (mem_range.mpr (Nat.mod_lt _ F.pos)),
    F.χ_mod,F.χ_add]
  ac_rfl

end Phase
end BSV2

