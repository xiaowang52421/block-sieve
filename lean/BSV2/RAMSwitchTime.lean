import BSV2.RAMSwitchSize

/-! Each change of axis takes O_b(S ell) visits, including scratch
writes, memory copies and the compaction of partial tiles. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary
variable {b n S : ℕ} {P : Layout S}

def rate (b : ℕ) := (32*b+72)*(2*RowMem.factor b)

theorem turn_bound (b n : ℕ) (P : Layout S) :
    turning b n P+units b n P ≤ (32*b+72)*ell n*units b n P := by
  have t : tiles b n P * Tile.time b (depth b n) ≤ (32*b+68)*ell n*units b n P :=
    (Nat.mul_le_mul_left (tiles b n P) (transpose_time n b)).trans_eq
      (by unfold units width; ring)
  have h : units b n P ≤ ell n*units b n P := Nat.le_mul_of_pos_left _ (Cost.ell_pos _)
  have e : turning b n P = area b n P + (tiles b n P * Tile.time b (depth b n)+tiles b n P) := by
    unfold turning Tile.cost area
    rw [mul_add,mul_one]
  rw [e,area_eq]
  linarith only [h,t,tile_bound b n P]

theorem both (hb : 2≤b) (hr : H n ≤ P.r) (hN : H n ≤ P.N)
    (h : P.e*P.r*P.N ≤ 33*S) :
    toBands b n P ≤ rate b*ell n*S ∧ toRows b n P ≤ rate b*ell n*S := by
  have z := (turn_bound b n P).trans (Nat.mul_le_mul_left _ (volume hb hr hN h))
  have e : (32*b+72)*ell n*(2*(RowMem.factor b*S)) = rate b*ell n*S := by
    unfold rate
    ring
  rw [e] at z
  exact ⟨(Nat.add_le_add_left (bands_le ..) _).trans z,
    (Nat.add_le_add_left (rows_le ..) _).trans z⟩

end BSV2.RAM.Switch
