import BSV2.BundleSend

/-! The complementary divisor of 1 has all digits maximal. This gives
a direct address for the local coefficient at v, without gathering
any additional polynomial. -/
namespace BSV2.Bundle
open Mixed Boundary BlockSieve.Digits ArithmeticFunction
variable {n b v P U : ℕ}

theorem top_index (hv : 0<v) : index (axes v) v = tau v-1 := by
  have h := (top_value (valid_axes v)).trans (number_eq hv)
  have hi : tau v-1 < volume (axes v) := by rw [volume_eq hv]; exact Nat.sub_lt (tau_pos hv) Nat.one_pos
  rw [volume_eq hv] at h
  have hh := index_value (valid_axes v) hi
  rw [show value (axes v) (tau v-1) = v from h] at hh
  exact hh

theorem Cut.first_end (h : Cut v P U) : value (axes v) (tau P-1) = P := by
  have hd := Nat.mem_divisors_self P h.left.ne'
  have hc := Nat.one_mem_divisors.mpr h.right.ne'
  have hh := h.index_eq hd hc
  rw [Nat.one_mul,top_index h.left,index_empty (P:=U) (d:=1)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).not_dvd_one),Nat.zero_mul,Nat.zero_add] at hh
  have hm := h.member hd hc
  rw [Nat.one_mul] at hm
  rw [← hh,value_index hm]

theorem single_address (o : Ordinary n v) :
    step n*(mult n v-1) + cardFactors (value (axes v) (mult n v-1)) =
      slot n (front n v) (front n v) := by
  have hc := front_cut n o.pos
  rw [mult,hc.first_end,slot,top_index hc.left]

theorem single_bound (l : Large n b) (o : Ordinary n v) :
    slot n (front n v) (front n v) < slots n := by
  have h := front_cut n o.pos
  have hm := h.slot_low o.gap (Nat.mem_divisors_self _ h.left.ne')
    (Nat.one_mem_divisors.mpr h.right.ne')
  exact (Nat.le_add_left ..).trans_lt (hm.trans_le (span_le (front_fit l v)))

theorem single_digit [NeZero b] (l : Large n b) (o : Ordinary n v) (F G : ℕ → ZMod b) :
    Radix.atDigit (base n) (out n v F G 0) (slot n (front n v) (front n v)) =
      (dirMul F G v).val := by
  have h := front_cut n o.pos
  have hx := h.clean l o (front_fit l v) F G (root n v 0)
  have he := single l o F G
  rw [readBack,Nat.div_one] at he
  rw [← he,ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt (hx.2 _)).symm

end BSV2.Bundle
