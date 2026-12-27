import BSV2.AppendixBankCost
import BSV2.SparseCountCubes

/-!
The same limit S / 2^(ell^8) covers every component. In particular
the bank never needs an unproved assumption about the number of active
axes. Each actual paired block fits by its injection into the address
grid. This also applies after restricting the active axes.
-/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor
variable {b j t v K k i B d a n N : ℕ} {A : Machines b}
  {s m w : Mem} {q : Part b}
open Cost Supply SparseCount Filter
variable {S L p G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

def limit (v S : ℕ) := S / 2^(v^8)

def topWidth (v S : ℕ) := Nat.log 2 (limit v S)

theorem design_limit (D : Design p d n L S) : D.layout.N ≤ limit (ell n) S := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(ell n^8))).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ D.layout.rankPos)).trans D.padOK

theorem cube_le (P : Pairs I) (z : Tags P) :
    2^dim P z ≤ Fintype.card (Address I) := by
  rw [← cube_card]
  apply Fintype.card_le_of_injective (SparseCount.decode P z)
  intro x y h
  exact eq_of_heq (Sigma.mk.inj ((cubes P).symm.injective h)).2

theorem width_mem (P : Pairs I) (z : Tags P) (h : Fintype.card (Address I) ≤ N) :
    dim P z ≤ Nat.log 2 N :=
  Nat.le_log_of_pow_le (by decide) ((cube_le P z).trans h)

theorem cube_width (D : Design p d n L S) (P : Pairs I) (z : Tags P)
    (h : Fintype.card (Address I) ≤ D.layout.N) :
    dim P z ≤ topWidth (ell n) S := width_mem P z (h.trans (design_limit D))

theorem power_le_padding {e : ℕ} (he : e ≤ ell n) :
    H n^e ≤ padding n := by
  have hx := Nat.pow_le_pow_left (height_lt n).le e
  rw [← pow_mul] at hx
  apply hx.trans
  unfold padding
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact (Nat.mul_le_mul_left _ he).trans ((pow_two _).ge.trans (ell_power n (by decide)))

theorem absorb {e u : ℕ} (hu : u ≤ limit (ell n) S * H n^e) (ha : e+a ≤ ell n) :
    u*H n^a ≤ S := by
  refine (Nat.mul_le_mul_right _ hu).trans ?_
  rw [mul_assoc,← pow_add]
  exact (Nat.mul_le_mul_left _ (power_le_padding ha)).trans (Nat.div_mul_le_self _ _)

theorem limit_eventually : ∀ᶠ n in atTop, ∀ S, Resolution n S → padding n ≤ S := by
  filter_upwards [short_absorb 2 8] with n hn
  intro S hs
  refine Nat.le_of_mul_le_mul_left ?_ (H_pos n)
  refine le_trans ?_ (hn.trans hs.2.2)
  have h := Nat.mul_le_mul_right (padding n) (height_lt n).le
  unfold padding at h
  rw [← pow_add] at h
  exact h.trans (Nat.pow_le_pow_right (by decide)
    (by have := ell_linear n (by decide : 1≤8);omega))

end BSV2.Appendix.Gen.Emit.Bank
