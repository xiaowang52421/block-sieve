import BSV2.RAMSwitchRun
import BSV2.RAMRowCost

/-! Compare the live tile volume with both compacted representations.
The partial-tile terms are kept in the exact capacities. -/
namespace BSV2.RAM.Switch
open RowMem Planes Wave FourierData Packed Boundary
variable {b n S : ℕ} {P : Layout S}

def units (b n : ℕ) (P : Layout S) := tiles b n P*width b n

theorem area_eq (b n : ℕ) (P : Layout S) :
    area b n P=units b n P+units b n P := by
  rw [area,Tile.cellSize,mul_add]
  rfl

theorem rows_le (b n : ℕ) (P : Layout S) :
    count n P (width b n) ≤ units b n P := by
  have h := chunk_cover P.N (lanes_pos b (H n))
  change P.N ≤ groups b n P * width b n at h
  calc
    _ ≤ (H n+3)*lines b n P*(groups b n P * width b n)*P.e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by unfold units tiles; ring

theorem bands_le (b n : ℕ) (P : Layout S) : bands b n P ≤ units b n P := by
  have h := chunk_cover P.r (lanes_pos b (H n))
  change P.r ≤ lines b n P * width b n at h
  calc
    _ ≤ groups b n P*(lines b n P * width b n * (H n+3))*P.e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    _ = _ := by unfold units tiles; ring

theorem volume (hb : 2≤b) (hr : H n ≤ P.r) (hN : H n ≤ P.N)
    (h : P.e*P.r*P.N ≤ 33*S) : units b n P ≤ 2*(RowMem.factor b*S) := by
  have he : groups b n P * width b n ≤ 2*P.N :=
    Cost.chunk_double ((lanes_height n b).trans hN)
  calc
    units b n P = (H n+3)*lines b n P*(groups b n P*width b n)*P.e := by
      unfold units tiles; ring
    _ ≤ (H n+3)*lines b n P*(2*P.N)*P.e :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = 2*count n P (width b n) := by unfold count lines; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (count_bound hb hr h)

theorem tile_bound (b n : ℕ) (P : Layout S) :
    tiles b n P ≤ units b n P := Nat.le_mul_of_pos_right _ (lanes_pos ..)

end BSV2.RAM.Switch
