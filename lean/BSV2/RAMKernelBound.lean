import BSV2.RAMTilePass
import BSV2.RAMShear

/-! Explicit connection between the instruction counts and the
conventional per-word and per-tile growth bounds. -/
namespace BSV2.RAM
open Planes Boundary

theorem Cube.time_le (b k : ℕ) :
    Cube.time b k ≤ (opCost b 4 8+19) * (k+1) * 2^k := by
  have hp : 1 ≤ 2^k := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_left k hp
  unfold Cube.time Cube.passCost
  nlinarith [Nat.zero_le (opCost b 4 8 * 2^k)]

theorem Tile.time_le (b k : ℕ) :
    Tile.time b k ≤ (32*b+68) * (k+1) * 2^k := by
  have hp : 1 ≤ 2^k := Nat.pow_pos (by decide)
  have hm := Nat.mul_le_mul_left k hp
  unfold Tile.time Tile.passCost
  nlinarith [Nat.zero_le (b*2^k)]

theorem lane_exp_lt (n b : ℕ) : laneExp b (H n) < ell n := by
  have h₁ := lanes_height n b
  have h₂ := Cost.height_lt n
  exact lt_of_not_ge (fun he => (h₁.trans_lt h₂).not_ge (Nat.pow_le_pow_right (by decide) he))

theorem transpose_time (n b : ℕ) :
    Tile.time b (laneExp b (H n)) ≤ (32*b+68)*ell n*lanes b (H n) :=
  (Tile.time_le ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lane_exp_lt n b)))

theorem tile_words [NeZero b] {n c d : ℕ} (hn : 0 < n) (hc : b+1 ≤ c)
    (hd : d+lanes b (H n)+lanes b (H n) < 2^wordBits n c) :
    Tile.Room b (laneExp b (H n)) (2^wordBits n c-1) d := by
  have hb := plane_space (b:=b) hn (show b ≤ c by omega)
  have hx : 2^(lanes b (H n)) ≤ n+2 := by
    have hy := (Nat.pow_le_pow_right (by decide : 0 < 2) (lanes_height n b))
    have hs := Cost.sqrt_lower hn
    have hp := Cost.H_pos n
    rw [show 2^H n = 2*2^(H n-1) by rw [← pow_succ',Nat.sub_add_cancel hp]] at hy
    nlinarith [Nat.sqrt_le n]
  have he := Nat.pow_le_pow_left hx c
  have hW := word_fits n (by omega : 0 < c)
  constructor
  · exact hb
  · change 2^((b+1)*lanes b (H n)) ≤ _
    rw [Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_right (by positivity) hc).trans (he.trans (by omega))
  · exact Nat.le_sub_one_of_lt hd

end BSV2.RAM
