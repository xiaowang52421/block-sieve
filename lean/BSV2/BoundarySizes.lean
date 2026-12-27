import BSV2.BoundaryPackets
import BSV2.ShortCost

/-!
Concrete lengths for the packed coefficient layout and all local keys.
The local exponent vector is encoded without the primes themselves, as those
primes do not enter the mixed-radix packing operations.
-/
namespace BSV2.Boundary
open Finset

variable {n m W H ell b v d : ℕ}

def slotBits (b : ℕ) : ℕ := Nat.clog 2 b
def laneExp (b H : ℕ) : ℕ := Nat.log 2 (H / (8*slotBits b))
def lanes (b H : ℕ) : ℕ := 2 ^ laneExp b H
def stride (ell : ℕ) : ℕ := 8192*ell^2+1
def operandLength (ell v : ℕ) : ℕ := stride ell * tau v
def bucketExp (ell v : ℕ) : ℕ := Nat.clog 2 (operandLength ell v)
def bucketLength (ell v : ℕ) : ℕ := 2 ^ bucketExp ell v
def headerBits (ell : ℕ) : ℕ := 30*ell*(ell+7) + 8*(64*ell)
def packetBits (b H ell : ℕ) : ℕ :=
  headerBits ell + 4 * (stride ell * packetCap H ell) * (slotBits b + 6)

theorem ell_eighth_power (ell : ℕ) (he : 64 ≤ ell) : 4 * ell^8 ≤ 2^ell := by
  induction ell, he using Nat.le_induction with
  | base => decide
  | succ ell he ih =>
    have hgrow : (ell+1)^8 ≤ 2*ell^8 := by
      have h0 : 64*(ell+1) ≤ 65*ell := by omega
      have h1 := Nat.pow_le_pow_left h0 8
      rw [mul_pow,mul_pow] at h1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (64:ℕ)^8 by decide)
      calc
        _ ≤ _ := h1
        _ ≤ (2*64^8)*ell^8 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by rw [mul_comm 2 (64^8), mul_assoc]
    rw [pow_succ 2 ell]
    exact (Nat.mul_le_mul_left _ hgrow).trans
      (by rw [mul_comm 2 (ell^8),← mul_assoc]; exact Nat.mul_le_mul_right _ ih)

theorem ell_power_le_height (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) :
    ell^8 ≤ H := by
  have hc : 1 < H := by
    by_contra! h
    have hl := Nat.clog_le_of_le_pow (b:=2) (y:=0) (show H ≤ 2^0 by omega)
    omega
  have h1 : 2^(ell-2) < H := by
    rw [show ell-2 = (Nat.clog 2 H).pred by rw [Nat.pred_eq_sub_one]; omega]
    exact Nat.pow_pred_clog_lt_self _ hc
  have h2 : 2^ell = 4*2^(ell-2) := by
    calc
      _ = 2^(2+(ell-2)) := by congr 1; omega
      _ = _ := by rw [pow_add]; rfl
  have hb := ell_eighth_power ell he
  rw [h2] at hb
  exact (Nat.le_of_mul_le_mul_left hb (by decide)).trans h1.le

theorem big_height (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) : 2048 ≤ H :=
  (by decide : 2048 ≤ 64^8).trans
    ((Nat.pow_le_pow_left he 8).trans (ell_power_le_height hell he))

theorem cap_domain (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) :
    ell^6 ≤ H :=
  (Nat.pow_le_pow_right (by omega) (by decide : 6 ≤ 8)).trans (ell_power_le_height hell he)

theorem slot_valid (b : ℕ) : b ≤ 2 ^ slotBits b :=
  Nat.le_pow_clog (by decide) _

theorem slot_pos (hb : 2 ≤ b) : 0 < slotBits b := Nat.clog_pos (by decide) hb

theorem bit_capacity (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hp : 300000*(slotBits b + 6) ≤ ell^4) : 8 * slotBits b ≤ H := by
  have h4 : ell^4 ≤ H :=
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8)).trans (ell_power_le_height hell he)
  omega

theorem lanes_pos (b H : ℕ) : 0 < lanes b H := by unfold lanes; positivity

theorem lanes_upper (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H) :
    8*slotBits b * lanes b H ≤ H := by
  have hs := slot_pos hb
  have hp : 0 < H/(8*slotBits b) := Nat.div_pos hsize (by omega)
  exact (Nat.mul_le_mul_left (8*slotBits b) (Nat.pow_log_le_self 2 hp.ne')).trans
    (Nat.mul_div_le _ _)

theorem lanes_lower (hb : 2 ≤ b) (H : ℕ) : H ≤ 16*slotBits b * lanes b H := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (H / (8*slotBits b))
  rw [Nat.pow_succ] at h
  have hs := slot_pos hb
  have ht : H < (lanes b H * 2) * (8*slotBits b) := (Nat.div_lt_iff_lt_mul (by omega)).mp h
  exact ht.le.trans_eq (by ring)

theorem lanes_le_height (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H) :
    lanes b H ≤ H := by
  have hp := slot_pos hb
  exact (Nat.le_mul_of_pos_left _ (show 0 < 8*slotBits b by omega)).trans
    (lanes_upper hb hsize)

theorem laneExp_le (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H)
    (hell : ell = Nat.clog 2 H + 1) : laneExp b H ≤ ell :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((lanes_le_height hb hsize).trans (log_height hell).le)

theorem packed_pair_bits (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H) :
    2 * lanes b H * slotBits b ≤ H/4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  exact le_trans (le_of_eq (by ring : 2*lanes b H*slotBits b*4 = 8*slotBits b*lanes b H))
    (lanes_upper hb hsize)

theorem stride_le (he : 1 ≤ ell) : stride ell ≤ 8193*ell^2 := by
  have hh : 1 ≤ ell^2 := one_le_pow₀ he
  unfold stride
  omega

theorem local_product_no_alias (hell : ell = Nat.clog 2 H + 1)
    (hv : v ∈ regular n m W H ell) :
    2*bigOmega v < stride ell := by
  have h := regular_omega_le hell hv
  unfold stride
  omega

theorem headerBits_le (he : 1 ≤ ell) : headerBits ell ≤ 752 * ell^2 := by
  have hi : ell ≤ ell^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ he
  unfold headerBits
  nlinarith only [hi]

theorem packetBits_scaled (hk : ell^6 ≤ H) (he : 1 ≤ ell) (b : ℕ) :
    packetBits b H ell * ell^4 ≤ 34000 * (slotBits b + 6) * H := by
  have hh : headerBits ell * ell^4 ≤ 752*H := by
    calc
      _ ≤ 752*ell^2*ell^4 := Nat.mul_le_mul_right _ (headerBits_le he)
      _ = 752*ell^6 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ hk
  have hk' := (packetCap_bounds hk he).1
  have hm : stride ell * packetCap H ell * ell^4 ≤ 8193*H := by
    calc
      _ ≤ 8193*ell^2 * packetCap H ell * ell^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (stride_le he))
      _ = 8193 * (packetCap H ell * ell^6) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hk'
  unfold packetBits
  rw [add_mul]
  calc
    _ ≤ 752*H + 4*(8193*H)*(slotBits b+6) := by
      apply Nat.add_le_add hh
      rw [mul_right_comm, mul_assoc 4]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ ≤ _ := by nlinarith

theorem packetBits_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hp : 300000*(slotBits b + 6) ≤ ell^4) :
    packetBits b H ell ≤ H/8 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ell^4 by positivity)
  calc
    _ = 8*(packetBits b H ell * ell^4) := by ring
    _ ≤ 8*(34000*(slotBits b + 6)*H) :=
      Nat.mul_le_mul_left _ (packetBits_scaled (cap_domain hell he) (by omega) b)
    _ = H*(272000*(slotBits b + 6)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem bucket_cover (ell v : ℕ) : operandLength ell v ≤ bucketLength ell v :=
  Nat.le_pow_clog (by decide) _

theorem bucket_lt_twice (ell : ℕ) (hv : 0 < v) (he : 1 ≤ ell) :
    bucketLength ell v < 2*operandLength ell v := by
  have ht : 1 < operandLength ell v := by
    have hd : 1 < stride ell := by
      unfold stride
      have : 1 ≤ ell^2 := one_le_pow₀ he
      omega
    exact hd.trans_le (Nat.le_mul_of_pos_right _ (tau_pos hv))
  have hb : 0 < bucketExp ell v := Nat.clog_pos (by decide) ht
  have h := Nat.pow_pred_clog_lt_self 2 ht
  change 2^(bucketExp ell v).pred < operandLength ell v at h
  calc
    _ = 2^(bucketExp ell v).pred * 2 := by
      rw [← pow_succ, show (bucketExp ell v).pred+1 = bucketExp ell v from Nat.succ_pred_eq_of_pos hb]
      rfl
    _ < _ := by rw [mul_comm 2]; exact Nat.mul_lt_mul_of_pos_right h (by decide)

theorem operandLength_bound (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hv : v ∈ regular n m W H ell) : operandLength ell v ≤ 2^(33*ell) := by
  have ht := (mem_regular.mp hv).2.1
  have h1 : 8193 ≤ 2^ell :=
    (by decide : 8193 ≤ 2^14).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : ell ≤ 2^ell := Nat.lt_two_pow_self.le
  have h3 : H ≤ 2^ell := (log_height hell).le
  calc
    _ ≤ (8193*ell^2)*H^30 := Nat.mul_le_mul (stride_le (by omega)) ht
    _ ≤ (2^ell*(2^ell)^2)*(2^ell)^30 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)) (Nat.pow_le_pow_left h3 30)
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem bucketExp_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hv : v ∈ regular n m W H ell) : bucketExp ell v ≤ 33*ell :=
  Nat.clog_le_of_le_pow (operandLength_bound hell he hv)

theorem exponent_fits (ell : ℕ) : 80*ell < 2^(ell+7) := by
  rw [pow_add]
  have h : ell < 2^ell := Nat.lt_two_pow_self
  omega

theorem index_fits (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hv : v ∈ regular n m W H ell) :
    2*bucketLength ell v < 2^(64*ell) := by
  unfold bucketLength
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_lt_pow_right (by decide) (by have := bucketExp_le hell he hv; omega)

theorem preparation_le (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hd : d ≤ ell) :
    H * (2^(H/4) * H^d) ≤ m := by
  have hbig := big_height hell he
  have hm : m ≠ 0 := by
    intro hm
    rw [hm] at hH
    simp at hH
    omega
  have h1 : 4*ell^2 ≤ H := by
    calc
      _ ≤ ell^6*ell^2 :=
        Nat.mul_le_mul_right _ ((by decide : 4 ≤ (64:ℕ)^6).trans (Nat.pow_le_pow_left he 6))
      _ = ell^8 := (pow_add ell 6 2).symm
      _ ≤ _ := ell_power_le_height hell he
  have h2 := Nat.mul_le_mul_left ell hd
  rw [← sq] at h2
  have h3 : ell ≤ ell^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h4 : ell + (H/4 + ell*d) ≤ Nat.log 2 m := by omega
  calc
    _ ≤ 2^ell * (2^(H/4)*(2^ell)^d) :=
      Nat.mul_le_mul (log_height hell).le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_height hell).le d))
    _ = 2^(ell+(H/4+ell*d)) := by rw [← pow_mul, ← pow_add, ← pow_add]
    _ ≤ 2^(Nat.log 2 m) := Nat.pow_le_pow_right (by decide) h4
    _ ≤ _ := Nat.pow_log_le_self _ hm

end BSV2.Boundary
