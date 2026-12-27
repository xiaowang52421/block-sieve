import BSV2.BoundaryTables

/-!
Exact cardinalities for the groups by padded row length.  Both the last
incomplete batch of rows and the last incomplete word within each row are
charged, even if an entire length class is empty.
-/

namespace BSV2.Boundary
open Finset

variable {n m W H ell b v i B : ℕ}

def levels (ell : ℕ) : Finset ℕ := range (33*ell+1)

def rowSet (n m W H ell i : ℕ) : Finset ℕ :=
  (regular n m W H ell).filter fun v => bucketExp ell v = i

def rows (n m W H ell i : ℕ) : ℕ := (rowSet n m W H ell i).card

/-- Number of physical words taken by t consecutive fields of width one lane. -/
def chunks (t B : ℕ) : ℕ := (t+B-1)/B

def rowBatches (n m W H ell b i : ℕ) : ℕ :=
  chunks (rows n m W H ell i) (lanes b H)

theorem chunk_cover (t : ℕ) (hb : 0 < B) : t ≤ chunks t B * B := by
  have hh : t+B-1 < chunks t B * B + B := Nat.lt_div_mul_add hb
  omega

theorem chunk_minimal (t q : ℕ) (hb : 0 < B) :
    chunks t B ≤ q ↔ t ≤ q * B := by
  unfold chunks
  rw [Nat.div_le_iff_le_mul hb]
  omega

theorem chunk_upper (t B : ℕ) : chunks t B * B ≤ t + B := by
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem chunk_two (t : ℕ) (hb : 0 < B) : chunks (2*t) B ≤ 2*chunks t B := by
  rw [chunk_minimal _ _ hb, mul_assoc]
  exact Nat.mul_le_mul_left _ (chunk_cover t hb)

theorem chunks_le (t : ℕ) (hb : 0 < B) : chunks t B ≤ t/B+1 := by
  rw [chunk_minimal _ _ hb, Nat.succ_mul]
  exact (Nat.lt_div_mul_add hb).le

theorem chunks_scaled (hb : 2 ≤ b) (t H : ℕ) :
    H * chunks t (lanes b H) ≤ 16 * slotBits b * t + H := by
  calc
    _ ≤ H * (t/(lanes b H) + 1) := Nat.mul_le_mul_left _ (chunks_le t (lanes_pos ..))
    _ = H * (t/(lanes b H)) + H := by rw [Nat.mul_succ]
    _ ≤ _ := by
      apply Nat.add_le_add_right
      exact ((Nat.mul_le_mul_right _ (lanes_lower hb H)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)))

theorem index_in_levels (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hv : v ∈ regular n m W H ell) :
    bucketExp ell v ∈ levels ell :=
  mem_range.mpr (Nat.lt_succ_of_le (bucketExp_le hell he hv))

/-- The grouping is a partition on the real rows, not just a bound on their sum. -/
theorem group_sum (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (n m W : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ levels ell, rows n m W H ell i * f i) =
      ∑ v ∈ regular n m W H ell, f (bucketExp ell v) := by
  have hf : ∀ v ∈ regular n m W H ell, bucketExp ell v ∈ levels ell :=
    fun _ h => index_in_levels hell he h
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun i _ => ?_
  have hi : ∀ v ∈ rowSet n m W H ell i, f (bucketExp ell v) = f i :=
    fun _ h => congrArg f (mem_filter.mp h).2
  exact (sum_const_nat hi).symm

theorem rows_sum_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hw : m ≤ W) (n : ℕ) :
    ∑ i ∈ levels ell, rows n m W H ell i ≤ 2*W := by
  have h := group_sum hell he n m W (fun _ => 1)
  simp only [mul_one,← card_eq_sum_ones] at h
  exact h.trans_le (regular_card_le n H ell hw)

theorem raw_volume_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W) :
    (∑ i ∈ levels ell, rows n m W H ell i * 2^i) ≤ 98316*W*H*ell^2 := by
  rw [group_sum hell he n m W (fun i => 2^i)]
  calc
    _ ≤ ∑ v ∈ regular n m W H ell, 2 * stride ell * tau v := by
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc]
      exact (bucket_lt_twice ell (v_pos (mem_regular.mp hx).1) (by omega)).le
    _ = 2 * stride ell * ∑ v ∈ regular n m W H ell, tau v := by rw [← mul_sum]
    _ ≤ 2*(8193*ell^2)*(6*W*H) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (stride_le (by omega))) (regular_tau_sum_le hm hH hw ell)
    _ = _ := by ring

theorem levels_size_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) :
    (levels ell).card ≤ H := by
  have hbase := cap_domain hell he
  have h34 : 34 * ell ≤ ell^6 := by
    calc
      _ ≤ ell^5 * ell :=
        Nat.mul_le_mul_right _ ((by decide : 34 ≤ 64^5).trans (Nat.pow_le_pow_left he 5))
      _ = _ := (pow_succ _ 5).symm
  rw [levels,card_range]
  omega

theorem pow_ell_le (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) :
    2^ell ≤ H^2 := by
  have hbig := big_height hell he
  have hc : 2^(ell-2) < H := by
    rw [show ell-2 = (Nat.clog 2 H).pred by rw [Nat.pred_eq_sub_one]; omega]
    exact Nat.pow_pred_clog_lt_self _ (by omega)
  calc
    _ = 2^(ell-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ ell)]
    _ = 2^(ell-2)*2^2 := pow_add _ _ _
    _ ≤ H*H := Nat.mul_le_mul hc.le (by omega)
    _ = _ := (sq _).symm

theorem length_le_poly (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hi : i ∈ levels ell) : 2^i ≤ H^66 := by
  have h1 : i ≤ 33*ell := Nat.le_of_lt_succ (mem_range.mp hi)
  calc
    _ ≤ 2^(33*ell) := Nat.pow_le_pow_right (by decide) h1
    _ = (2^ell)^33 := by rw [mul_comm 33,pow_mul]
    _ ≤ (H^2)^33 := Nat.pow_le_pow_left (pow_ell_le hell he) _
    _ = _ := (pow_mul H 2 33).symm

theorem length_sum_le (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) :
    (∑ i ∈ levels ell, 2^i) ≤ m := by
  have hbig := big_height hell he
  calc
    _ ≤ ∑ _i ∈ levels ell, H^66 := sum_le_sum fun _ hi => length_le_poly hell he hi
    _ ≤ H * H^66 := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (levels_size_le hell he)
    _ = H^67 := (pow_succ' ..).symm
    _ ≤ H^128 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := height_128_le hH hbig

theorem column_tails_le (hH : H = Nat.log 2 m + 1) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4) :
    (∑ _i ∈ levels ell, lanes b H) ≤ m := by
  have hbig := big_height hell he
  rw [sum_const,smul_eq_mul]
  calc
    _ ≤ H*H := Nat.mul_le_mul (levels_size_le hell he)
      (lanes_le_height hb (bit_capacity hell he hp))
    _ = H^2 := (sq _).symm
    _ ≤ H^128 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := height_128_le hH hbig

/-- Bound on the number of gate positions executed after packing independent rows. -/
def volumeFactor (b : ℕ) : ℕ := 1573056 * slotBits b + 1

theorem batched_volume_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W) (hb : 2 ≤ b) :
    (∑ i ∈ levels ell, rowBatches n m W H ell b i * 2^i) ≤
      volumeFactor b * W * ell^2 := by
  have hbig := big_height hell he
  have he2 : 1 ≤ ell^2 := one_le_pow₀ (by omega)
  have htail : (∑ i ∈ levels ell, 2^i) ≤ W*ell^2 :=
    (length_sum_le hH hell he).trans (hw.trans (Nat.le_mul_of_pos_right _ he2))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
  calc
    _ = ∑ i ∈ levels ell, H * (rowBatches n m W H ell b i * 2^i) := mul_sum .. 
    _ ≤ ∑ i ∈ levels ell, (16*slotBits b*(rows n m W H ell i * 2^i) + H*2^i) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc (16*slotBits b), ← add_mul]
      exact Nat.mul_le_mul_right _ (chunks_scaled hb _ _)
    _ = 16*slotBits b * (∑ i ∈ levels ell, rows n m W H ell i * 2^i) +
        H * (∑ i ∈ levels ell, 2^i) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 16*slotBits b * (98316*W*H*ell^2) + H * (W*ell^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (raw_volume_le hm hH hell he hw)) (Nat.mul_le_mul_left _ htail)
    _ = _ := by unfold volumeFactor; ring

theorem batched_height_le (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4) (n : ℕ) :
    (∑ i ∈ levels ell, rowBatches n m W H ell b i * lanes b H) ≤ 3*W := by
  calc
    _ ≤ ∑ i ∈ levels ell, (rows n m W H ell i + lanes b H) :=
      sum_le_sum fun _ _ => chunk_upper _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h1 := rows_sum_le hell he hw n
      have h2 := column_tails_le hH hell he hb hp
      omega

end BSV2.Boundary
