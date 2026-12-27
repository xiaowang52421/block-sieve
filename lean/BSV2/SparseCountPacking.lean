import BSV2.SparseCountGroup

/-!
The word layout is fixed across changes of k. Replicate a k-input circuit
across B independent lanes, taking k consecutive packed words as one batch.
The only padding is the final incomplete batch.
-/
namespace BSV2.SparseCount
open Boundary
variable {ell H b r k B n i x : ℕ}

theorem nested_chunks (r : ℕ) (hk : 0 < k) (hB : 0 < B) :
    chunks (chunks r B) k = chunks r (k*B) := by
  have h : ∀ z, chunks (chunks r B) k ≤ z ↔ chunks r (k*B) ≤ z := by
    intro z
    rw [chunk_minimal _ _ hk,chunk_minimal _ _ hB,chunk_minimal _ _ (Nat.mul_pos hk hB),
        mul_assoc z]
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

def unpackIndex (B k i : ℕ) := (i/B/k,i/B%k,i%B)
def repackIndex (B k : ℕ) (x : ℕ × ℕ × ℕ) := (x.1*k+x.2.1)*B+x.2.2

theorem index_roundtrip (B k i : ℕ) : repackIndex B k (unpackIndex B k i) = i := by
  simp only [repackIndex,unpackIndex]
  rw [Nat.mul_comm _ k,Nat.div_add_mod,Nat.mul_comm _ B,Nat.div_add_mod]

theorem index_bounds (hk : 0 < k) (hB : 0 < B) (hi : i < r) :
    i/B/k < chunks r (k*B) ∧ i/B%k < k ∧ i%B < B := by
  refine ⟨?_,Nat.mod_lt _ hk,Nat.mod_lt _ hB⟩
  rw [Nat.div_div_eq_div_mul,mul_comm B]
  exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos hk hB)).mpr
    (hi.trans_le (chunk_cover r (Nat.mul_pos hk hB)))

theorem words_compatible (hk : 0 < k) (hB : 0 < B) (j l : ℕ) (hj : j < k) (hl : l < B)
    (t : ℕ) : unpackIndex B k ((t*k+j)*B+l) = (t,j,l) := by
  have q1 : ((t*k+j)*B+l)/B = t*k+j := by
    rw [add_comm,Nat.add_mul_div_right _ _ hB,Nat.div_eq_of_lt hl,zero_add]
  have q2 : (t*k+j)/k = t := by
    rw [add_comm,Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt hj,zero_add]
  have r1 : ((t*k+j)*B+l)%B = l := by rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl]
  have r2 : (t*k+j)%k = j := by rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj]
  simp only [unpackIndex,q1,q2,r1,r2]

theorem lanes_le (hH : 1 ≤ H) (hb : 2 ≤ b) : lanes b H ≤ H := by
  by_cases hsize : 8*slotBits b ≤ H
  · exact lanes_le_height hb hsize
  · rw [lanes,laneExp,Nat.div_eq_of_lt (by omega : H < 8*slotBits b),Nat.log_zero_right,pow_zero]
    exact hH

theorem room (he : 2 ≤ ell) (hh : H < 2^ell) (hr : 2^(ell^8) ≤ r) : 2*H^2 ≤ r := by
  have he8 : 2*ell+1 ≤ ell^8 := by
    have h7 : 3 ≤ ell^7 :=
      (by decide : 3 ≤ (2:ℕ)^7).trans (Nat.pow_le_pow_left he _)
    have h8 := Nat.mul_le_mul_right ell h7
    rw [← pow_succ] at h8
    change 3*ell ≤ ell^8 at h8
    omega
  calc
    _ ≤ 2*(2^ell)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh.le _)
    _ = 2^(2*ell+1) := by rw [pow_succ' 2 (2*ell),mul_comm 2 ell,pow_mul]
    _ ≤ _ := (Nat.pow_le_pow_right (by decide) he8).trans hr

theorem batch_room (he : 2 ≤ ell) (hH : 1 ≤ H) (hh : H < 2^ell) (hr : 2^(ell^8) ≤ r)
    (hb : 2 ≤ b) (hk : k ≤ 2*H) : k*lanes b H ≤ r := by
  have ht := room he hh hr
  rw [sq,← mul_assoc] at ht
  exact (Nat.mul_le_mul hk (lanes_le hH hb)).trans ht

theorem padded_volume (hb : 2 ≤ b) (hroom : k*lanes b H ≤ r) :
    3*chunks r (k*lanes b H)*k*H ≤ 96*slotBits b*r := by
  have h1 := lanes_lower hb H
  have h2 := chunk_upper r (k*lanes b H)
  calc
    _ ≤ 3*chunks r (k*lanes b H)*k*(16*slotBits b*lanes b H) := Nat.mul_le_mul_left _ h1
    _ = 48*slotBits b*(chunks r (k*lanes b H)*(k*lanes b H)) := by ring
    _ ≤ 48*slotBits b*(2*r) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- Three table lookups for each scalar instruction, replicated across B lanes. -/
def packed (r b H k x : ℕ) := chunks r (k*lanes b H)*(3*x)

theorem packed_le {cap : ℝ} (hb : 2 ≤ b) (hroom : k*lanes b H ≤ r)
    (hp : 0 ≤ cap) (hx : (x:ℝ) ≤ k * cap) :
    (packed r b H k x:ℝ)*H ≤ 96*(slotBits b:ℝ)*r*cap := by
  let m := chunks r (k*lanes b H)
  have hv : (3:ℝ)*m*k*H ≤ 96*(slotBits b:ℝ)*r := by exact_mod_cast padded_volume hb hroom
  rw [packed,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ (m:ℝ)*(3*(k*cap))*H := by gcongr
    _ = 3*(m:ℝ)*k*H*cap := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv hp

end BSV2.SparseCount
