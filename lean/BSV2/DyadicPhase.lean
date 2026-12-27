import BSV2.Fourier
import BSV2.RAMArithmetic

/-! Exact word arithmetic over 2^X+1. No primality assertion about
the modulus is made. The half-period is -1 and 2 is a unit. -/
namespace BSV2.Dyadic
open Finset
variable {R : Type*} [CommRing R] {X k N j : ℕ}

def modulus (X : ℕ) := 2^X+1
abbrev Ring (X : ℕ) := ZMod (modulus X)
instance (X : ℕ) : NeZero (modulus X) := ⟨Nat.succ_ne_zero _⟩

theorem half (X : ℕ) : (2:Ring X)^X = -1 := by
  rw [← add_eq_zero_iff_eq_neg]
  have h := ZMod.natCast_self (modulus X)
  unfold modulus at h
  push_cast at h
  exact h

theorem period (X : ℕ) : (2:Ring X)^(2*X) = 1 := by
  rw [two_mul,pow_add,half,neg_mul_neg,one_mul]

theorem two_unit (hx : 0 < X) : IsUnit (2:Ring X) := by
  apply IsUnit.of_mul_eq_one ((2:Ring X)^(2*X-1))
  rw [← pow_succ',Nat.sub_add_cancel (by omega),period]

theorem sep_half (z : R) (hu : IsUnit (2:R))
    (hz : 1 < 2^k → z^(2^k/2) = -1) (hj : 0 < j) (hl : j < 2^k) :
    IsUnit (z^j-1) := by
  induction k generalizing z j with
  | zero => simp only [pow_zero] at hl; omega
  | succ k ih =>
    rw [pow_succ] at hz hl
    have h2 := hz (by omega)
    rw [Nat.mul_div_cancel _ (by decide : 0 < 2)] at h2
    rcases Nat.even_or_odd j with ⟨i,hi⟩|⟨i,hi⟩
    · rw [hi,← two_mul, pow_mul]
      refine ih (z^2) ?_ (by omega) (by omega)
      intro h
      have hd : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by rintro rfl; simp at h)
      rw [← pow_mul,Nat.mul_div_cancel' hd,h2]
    · have h3 : (z^j)^(2^k) = -1 := by
        rw [← pow_mul,Nat.mul_comm,pow_mul,h2,hi,pow_succ,pow_mul]
        simp
      have hs : IsUnit ((z^j)^(2^k)-1) := by
        rw [h3,show (-1:R)-1= -2 by ring]
        exact hu.neg
      rw [← mul_geom_sum] at hs
      exact isUnit_of_mul_isUnit_left hs

def root (X N : ℕ) : Ring X := 2^(2*X/N)
def inverseScale (X k : ℕ) : Ring X := 2^(2*X-k)

theorem root_period (hd : N ∣ 2*X) : root X N ^ N = 1 := by
  rw [root,← pow_mul,Nat.div_mul_cancel hd,period]

theorem root_half (hd : 2^k ∣ 2*X) (h : 1 < 2^k) : root X (2^k) ^ (2^k/2) = -1 := by
  have he : 2 ∣ (2:ℕ)^k := dvd_pow_self _ (by rintro rfl; simp at h)
  have eq : 2*X/2^k * (2^k/2) = X := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Nat.mul_assoc,Nat.div_mul_cancel he,Nat.div_mul_cancel hd,Nat.mul_comm]
  rw [root,← pow_mul,eq,half]

theorem scale_eq (hx : 0 < X) (hd : 2^k ∣ 2*X) :
    inverseScale X k * ((2^k:ℕ):Ring X) = 1 := by
  have h := Nat.le_of_dvd (show 0 < 2*X by omega) hd
  have h' := Nat.lt_two_pow_self (n:=k)
  rw [inverseScale,Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel (by omega),period]

def phase (hx : 0 < X) (hd : 2^k ∣ 2*X) : Phase (Ring X) (2^k) where
  pos := by positivity
  root := root X (2^k)
  inv := inverseScale X k
  periodic := root_period hd
  sep := fun _ hj hl => sep_half _ (two_unit hx) (root_half hd) hj hl
  scale := scale_eq hx hd

end BSV2.Dyadic
