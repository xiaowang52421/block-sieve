import BSV2.SparseCountPacking

/-!
Common constants for packed scans. The rank e, group count r, base
modulus b and the interpolation characteristic p are separate inputs.
-/
namespace BSV2.SparseCount
open Real
variable {G H ell e r b p q h D N k : ℕ} {α : ℝ} {F f : ℕ → ℕ → ℕ}

structure Bounds (G H ell e r b p q : ℕ) (α : ℝ) (F f : ℕ → ℕ → ℕ) : Prop where
  height : 1 ≤ H
  large : 2 ≤ ell
  logarithm : H < 2^ell
  axes : G ≤ 2*H
  power : ∃ t : ℕ, G = 2^t
  rank : 1 ≤ e
  groups : 2^(ell^8) ≤ r
  modulus : 2 ≤ b
  characteristic : 2 ≤ p
  lower : (1:ℝ)/2 ≤ α
  upper : α ≤ 1
  dense : DenseLaw e ell q α F
  node : NodeLaw H ell q f

noncomputable def target (e r N H : ℕ) (α : ℝ) (h : ℕ) :=
  (e:ℝ)*r*N*Cost.profile H α h

def rate (b ell q D : ℕ) :=
  5000*Boundary.slotBits b*ell^(q+1)*ratioCost D ell*spread D ell

def totalRate (b ell q D : ℕ) :=
  (5+(6*ell+8)*D)*rate b ell q D

def exponent (q d : ℕ) := q+4*d+80

theorem target_nonneg (e r N H : ℕ) (α : ℝ) (h : ℕ) :
    0 ≤ target e r N H α h := mul_nonneg (by positivity) (profile_nonneg ..)

theorem unit_target (ha : 0 ≤ α) (ha' : α ≤ 1) (hH : 1 ≤ H) (hh : h ≤ H) (e r N : ℕ) :
    (e:ℝ)*r*N ≤ 4*target e r N H α h := by
  have ht := profile_unit ha ha' hH hh
  exact (le_mul_of_one_le_right (by positivity) ht).trans_eq
    (by unfold target; ring)

theorem ratioCost_one (D : ℕ) (he : 1 ≤ ell) : 1 ≤ ratioCost D ell := by
  unfold ratioCost
  exact Nat.mul_pos (by positivity) (by positivity)

theorem rate_lower (he : 1 ≤ ell) (b q D : ℕ) :
    384*Boundary.slotBits b ≤ rate b ell q D := by
  have hp := ratioCost_one D he
  have hs := spread_one D he
  unfold rate
  exact ((Nat.mul_le_mul_right _ (by decide : 384 ≤ (5000:ℕ))).trans
    (Nat.le_mul_of_pos_right _ (show 0 < ell^(q+1) by positivity))).trans
    ((Nat.le_mul_of_pos_right _ hp).trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem rate_four (he : 1 ≤ ell) (hb : 2 ≤ b) (q D : ℕ) : 4 ≤ rate b ell q D := by
  have hs := Boundary.slot_pos hb
  exact (by omega : 4 ≤ 384*Boundary.slotBits b).trans (rate_lower he b q D)

theorem rate_dense (he : 1 ≤ ell) (b q D : ℕ) :
    288*Boundary.slotBits b * ell^q * spread D ell ≤ rate b ell q D := by
  unfold rate
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (by decide : 288 ≤ (5000:ℕ)))
    (Nat.pow_le_pow_right he (by omega))).trans
      (Nat.le_mul_of_pos_right _ (ratioCost_one D he)))

theorem totalRate_upper (he : 1 ≤ ell) (b q D : ℕ) :
    totalRate b ell q D ≤
      95000 * 2^50 * Boundary.slotBits b * (D+1)^4 * ell^(q+8) := by
  have h : 5+(6*ell+8)*D ≤ 19*(D+1)*ell := by
    have hi : D ≤ D*ell := Nat.le_mul_of_pos_right _ he
    nlinarith only [hi,he]
  exact (Nat.mul_le_mul_right (rate b ell q D) h).trans_eq
    (by unfold rate ratioCost spread; rw [pow_succ,pow_add]; ring)

theorem totalRate_le {d : ℕ} (he : 2 ≤ ell) (hb : Boundary.slotBits b ≤ ell)
    (hD : D ≤ ell^d) (q : ℕ) :
    totalRate b ell q D ≤ ell^(exponent q d) := by
  have hp : 1 ≤ ell^d := Nat.one_le_pow _ _ (by omega)
  have ht : 95000*2^50*2^4 ≤ ell^71 :=
    (by decide : (95000:ℕ)*2^50*2^4 ≤ 2^71).trans (Nat.pow_le_pow_left he 71)
  calc
    _ ≤ _ := totalRate_upper (by omega : 1 ≤ ell) b q D
    _ ≤ 95000*2^50*ell*(2*ell^d)^4*ell^(q+8) := by
      have h : D+1 ≤ 2*ell^d := by omega
      gcongr
    _ = (95000*2^50*2^4)*ell*ell^(d*4)*ell^(q+8) := by rw [pow_mul]; ring
    _ ≤ ell^71*ell*ell^(d*4)*ell^(q+8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht))
    _ = _ := by rw [← pow_succ,← pow_add,← pow_add]; unfold exponent; congr 1; omega

theorem rate_real (b ell q D : ℕ) :
    (rate b ell q D:ℝ) = 5000*(Boundary.slotBits b:ℝ)*(ell:ℝ)^(q+1)*ratioCost D ell*spread D ell := by
  unfold rate
  push_cast
  rfl

theorem Bounds.half (h : Bounds G H ell e r b p q α F f) : 1 ≤ ell :=
  (by decide : 1 ≤ 2).trans h.large

theorem Bounds.nonneg (h : Bounds G H ell e r b p q α F f) : 0 ≤ α :=
  (by norm_num : (0:ℝ) ≤ 1/2).trans h.lower

theorem Bounds.room (h : Bounds G H ell e r b p q α F f) (hk : k ≤ 2*H) :
    k*Boundary.lanes b H ≤ r :=
  batch_room h.large h.height h.logarithm h.groups h.modulus hk

end BSV2.SparseCount
