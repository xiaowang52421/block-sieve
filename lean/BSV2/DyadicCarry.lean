import BSV2.DyadicBox

/-! Recombination with one carry between neighbouring groups. -/
namespace BSV2.Dyadic
open Finset
variable {E : Type*} [CommRing E] {Q L d a b u v r w c : ℕ}

theorem carry_iff (hw : w < 2*L) (hr : r < L) :
    c*L+w = d*L+r ↔ w=r ∧ c=d ∨ w=L+r ∧ c=d-1 ∧ 0<d := by
  rcases lt_trichotomy c d with h|h|h
  · rcases eq_or_lt_of_le (show c.succ ≤ d from h) with he|hl
    · rw [← he,Nat.succ_mul]
      omega
    · have hh := Nat.mul_le_mul_right L hl
      rw [Nat.succ_mul,Nat.succ_mul] at hh
      omega
  · subst c
    omega
  · have hh := Nat.mul_le_mul_right L h
    rw [Nat.succ_mul] at hh
    omega

theorem carry_weight (z : E) (hu : u < L) (hv : v < L) (hr : r < L) :
    (if a*L+u+(b*L+v) = d*L+r then z else 0) =
      (if u+v=r ∧ a+b=d then z else 0) +
      if 0<d then (if u+v=L+r ∧ a+b=d-1 then z else 0) else 0 := by
  rw [show a*L+u+(b*L+v) = (a+b)*L+(u+v) by ring]
  have hc := carry_iff (c:=a+b) (d:=d) (w:=u+v) (by omega) hr
  split_ifs <;> (try simp only [add_zero,zero_add]) <;> omega

theorem product_blocks (x y : ℕ → E) (Q L t : ℕ) :
    product (Q*L) x y t =
      ∑ u ∈ range L, ∑ v ∈ range L, ∑ a ∈ range Q, ∑ b ∈ range Q,
        if a*L+u+(b*L+v)=t then x (a*L+u)*y (b*L+v) else 0 := by
  unfold product
  simp_rw [sum_blocks Q L]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv => lhs; arg 2; ext a; rw [sum_comm]
  rw [sum_comm]

theorem product_carry (x y : ℕ → E) (Q d : ℕ) (hr : r < L) :
    product (Q*L) x y (d*L+r) =
      box Q L x y d r + if 0<d then box Q L x y (d-1) (L+r) else 0 := by
  rw [product_blocks]
  unfold box
  by_cases hd : 0 < d
  · simp only [hd,↓reduceIte,← sum_add_distrib]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simpa only [hd,↓reduceIte] using
      carry_weight (a:=a) (b:=b) (d:=d) (x (a*L+u)*y (b*L+v)) (mem_range.mp hu) (mem_range.mp hv) hr
  · simp only [hd,↓reduceIte,add_zero]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simpa only [hd,↓reduceIte,add_zero] using
      carry_weight (a:=a) (b:=b) (d:=d) (x (a*L+u)*y (b*L+v)) (mem_range.mp hu) (mem_range.mp hv) hr

end BSV2.Dyadic
