import BSV2.AppendixProductSchedule

/-! A quadratic arena suffices even with all sheets of a transform
kept simultaneously. The number of words includes the output area. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}
open ShortCost
variable {Q U : ℕ}

theorem shrinks (hl : l=2 ∨ l=3) (hb : 32<bits u) :
    radix l u * (degree l u)^2 ≤ u^2 := by
  have hu := large_input hb
  have hn : 144 * radix l u ≤ u := by
    have h : (144*radix l u)^2 ≤ u^2 :=
      calc
        _ = 144^2*(radix l u)^2 := mul_pow ..
        _ ≤ 144^2*(144*u) := Nat.mul_le_mul_left _ (radix_upper hl (by omega)).le
        _ = 144^3*u := by ring
        _ ≤ u^2 := by rw [sq];exact Nat.mul_le_mul_right u (by omega)
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp h
  calc
    _ ≤ radix l u * (radix l u)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree_le hl u) _)
    _ ≤ radix l u * (144*u) := Nat.mul_le_mul_left _ (radix_upper hl (by omega)).le
    _ = (144*radix l u)*u := by ring
    _ ≤ u^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn

def volume (Q U : ℕ) := Q*U^2
def storage (Q U : ℕ) := 9*volume Q U

theorem volume_decreases (hl : l=2 ∨ l=3) (Q U i : ℕ) :
    volume (rows l Q U i) (size l U i) ≤ volume Q U := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    by_cases hi : 32 < bits (size l U i)
    · rw [size_large hi,rows_large Q hi,volume,mul_assoc]
      exact (Nat.mul_le_mul_left _ (shrinks hl hi)).trans ih
    rw [size_small (le_of_not_gt hi),rows_small Q (le_of_not_gt hi)]
    exact ih

theorem pair_room (hq : volume q u ≤ volume Q U) :
    q*u≤volume Q U ∧ q*(2*u)≤2*volume Q U := by
  have h := (Nat.mul_le_mul_left q (Nat.le_self_pow (by decide : 2≠0) u)).trans hq
  rw [show q*(2*u)=2*(q*u) by ring]
  exact ⟨h,by omega⟩

theorem sheets_room (hl : l=2 ∨ l=3) (hb : 32<bits u)
    (hq : volume q u ≤ volume Q U) :
    let n := radix l u
    let c := degree l u
    let k := radixExp l u
    q*n*(2*c)≤2*volume Q U ∧ (k+1)*(q*n*c)≤3*volume Q U := by
  have hu : 0<u := by have := large_input hb;omega
  have hx : volume (q*radix l u) (degree l u) ≤ volume Q U := by
    rw [volume,mul_assoc]
    exact (Nat.mul_le_mul_left _ (shrinks hl hb)).trans hq
  have hs : radixExp l u + 1 ≤ 3*degree l u := by
    have h₁ := degree_twice hl hu
    have h₂ := degree_pos hl hu
    have h₃ := (Nat.lt_two_pow_self (n:=radixExp l u)).trans_le
      (Nat.pow_le_pow_left (lam_bound hl).1 _)
    change radixExp l u < radix l u at h₃
    omega
  refine ⟨(pair_room hx).2,?_⟩
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [show 3*degree l u*(q*radix l u*degree l u) =
    3*volume (q*radix l u) (degree l u) by unfold volume;ring]
  exact Nat.mul_le_mul_left _ hx


end BSV2.Appendix.Product
