import BSV2.BundleLinks

/-! Truncation permits the same constant-cost update at every row,
including unused prefixes that would not fit without truncation. -/
namespace BSV2.Bundle
open Radix Finset
variable {n b v i P c j : ℕ}

def stored (n : ℕ) (f : ℕ → ZMod b) (v i : ℕ) := sourceValue n f v i % limit n

theorem limit_pos (n : ℕ) : 0 < limit n := pow_pos (base_pos n) _

theorem stored_lt (n : ℕ) (f : ℕ → ZMod b) (v i : ℕ) : stored n f v i < limit n :=
  Nat.mod_lt _ (limit_pos n)

theorem Large.radix (l : Large n b) : 2*b ≤ base n := by
  have he : 0 < ell n := Nat.succ_pos _
  have hh : H n < 2^ell n := Boundary.log_height rfl
  have hk := Nat.pow_le_pow_right (by decide : 0<2) (by omega : ell n ≤ 63*ell n)
  have hc := safe_room n
  unfold safe at hc
  have := l.ring
  omega

theorem Large.bound (l : Large n b) : b < limit n := by
  have := l.radix
  have := l.base_le
  have := l.positive
  omega

theorem stored_zero [NeZero b] (l : Large n b) (f : ℕ → ZMod b) (hv : 0<v) :
    stored n f v 0 = (f v).val := by
  have he := (row_cut hv 0).mul
  rw [part_zero,Nat.one_mul] at he
  rw [stored,sourceValue,part_zero,he,prefix_one,Nat.mod_eq_of_lt ((ZMod.val_lt _).trans l.bound)]

theorem stored_step (n : ℕ) (f : ℕ → ZMod b) (hv : 0<v) (hi : i<degree v) :
    stored n f v (i+1) =
      (stored n f (lower v i) (down v i) +
        if delta n (part v i) (exponent v (i+1)) < slots n then
          stored n f v i * base n ^ delta n (part v i) (exponent v (i+1)) else 0) % limit n := by
  unfold stored
  rw [source_step n f hv hi]
  split
  · rw [Nat.mod_add_mod,Nat.add_mod]
    conv => rhs; rw [Nat.add_mod,Nat.mod_mul_mod]
  · next h =>
    have hd := pow_dvd_pow (base n) (le_of_not_gt h)
    have hz : sourceValue n f v i * base n ^ delta n (part v i) (exponent v (i+1)) % limit n = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _)
    rw [Nat.add_mod,hz,Nat.add_zero,Nat.mod_mod]

theorem prefix_small [NeZero b] (l : Large n b) (o : Ordinary n v) (h : Cut v P c)
    (hp : Boundary.tau P ≤ cap n) (f : ℕ → ZMod b) :
    prefixWord n P c f < limit n := by
  have ht : Boundary.tau P ≤ H n^30 :=
    (Nat.le_mul_of_pos_right _ (Boundary.tau_pos h.right)).trans (h.tau_eq.ge.trans o.count)
  have ha := l.weight ht (fun d => (f (c*d)).val) (fun _ _ => (ZMod.val_lt _).le)
  have hh := (Nat.pow_le_pow_right (height_pos n) (by decide : 31 ≤ 62)).trans_lt l.strict
  have hb := safe_room n
  apply sparse_lt l.slots_pos (base_pos n) (ha.trans_lt (hh.trans_le (by omega)))
  intro d hd
  have hu := Nat.mem_divisors_self c h.right.ne'
  have he := h.slot_low o.gap hd hu
  exact (Nat.le_add_left _ _).trans_lt (he.trans_le (span_le hp))

end BSV2.Bundle
