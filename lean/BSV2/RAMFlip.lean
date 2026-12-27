import BSV2.RAMCubeRun

/-! Arithmetic addresses for a single bit exchange. -/
namespace BSV2.RAM.Tile
open Packed.Bits
variable {j k x : ℕ}

theorem xor_low (hx : x.testBit j = false) : x ^^^ 2^j = x+2^j := by
  induction j generalizing x with
  | zero =>
    have he := Nat.mod_two_eq_zero_iff_testBit_zero.mpr hx
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    cases r with
    | zero =>
      rw [hx,Nat.testBit_zero]
      simp [show (x+1)%2=1 by omega]
    | succ r =>
      rw [Nat.testBit_succ,Nat.testBit_succ,show (x+2^0)/2=x/2 by omega]
      simp
  | succ j ih =>
    rw [Nat.testBit_succ] at hx
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    cases r with
    | zero =>
      rw [Nat.testBit_zero,Nat.testBit_zero,pow_succ,Nat.add_mul_mod_self_right]
      simp
    | succ r =>
      rw [Nat.testBit_succ,Nat.testBit_succ,pow_succ,Nat.add_mul_div_right _ _ (by decide),
        ← ih hx,Nat.testBit_xor,Nat.testBit_two_pow]
      simp

theorem pair_val (hj : j < k) (i : Ix k) :
    (flip j i).val = i.val ^^^ 2^j := Nat.mod_eq_of_lt (Cube.partner_lt i hj)

theorem low (hj : j < k) (i : Ix k) (hi : bit i j = false) :
    (flip j i).val = i.val+2^j := (pair_val hj i).trans (xor_low hi)

theorem twice (j : ℕ) (i : Ix k) : flip j (flip j i) = i := by
  apply Packed.Bits.ext
  intro r hr
  rw [bit_flip _ _ hr,bit_flip _ _ hr]
  cases bit i r <;> cases decide (j=r) <;> rfl

theorem high (hj : j < k) (i : Ix k) (hi : bit i j = true) :
    i.val = (flip j i).val+2^j := by
  have hflip : bit (flip j i) j = false := by rw [bit_flip _ _ hj,hi]; simp
  have h := low hj _ hflip
  rwa [twice j] at h

theorem index_bit (hj : j < k) (i : Ix k) (a : ℕ) :
    (a*2^k+i.val).testBit j = bit i j := by
  rw [Nat.mul_comm,Nat.testBit_two_pow_mul_add _ i.isLt,ite_eq_left hj]
  rfl

end BSV2.RAM.Tile
