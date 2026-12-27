import BSV2.BoundaryBatch

/-!
Operations on the packed rows of Section 6. The counts include both operand
transpositions, the doubled product width, the incomplete row and column
tiles, and an initial pass (for padding) at every tile.
-/
namespace BSV2.Boundary
open Finset
variable {n m W H ell b B : ℕ}

theorem tagged_word_fits (hb : 2 ≤ b) (hsize : 8*slotBits b ≤ H) :
    (slotBits b + 6) * lanes b H ≤ H := by
  have := slot_pos hb
  exact (Nat.mul_le_mul_right _ (show slotBits b + 6 ≤ 8*slotBits b by omega)).trans
    (lanes_upper hb hsize)

theorem expansion_fits (hb : 2 ≤ b) (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hp : 300000*(slotBits b+6) ≤ ell^4) :
    stride ell * packetCap H ell ≤ lanes b H := by
  have hs := slot_pos hb
  have hpkt := packetBits_le hell he hp
  unfold packetBits at hpkt
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 16 * slotBits b by omega)
  calc
    _ = 4*(4*(stride ell * packetCap H ell)*slotBits b) := by ring
    _ ≤ 4*(4*(stride ell * packetCap H ell)*(slotBits b+6)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ H := by omega
    _ ≤ _ := lanes_lower hb H

theorem packet_fits (hb : 2 ≤ b) (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell)
    (hp : 300000*(slotBits b+6) ≤ ell^4) :
    packetCap H ell ≤ lanes b H :=
  (Nat.le_mul_of_pos_left _ (show 0 < stride ell from Nat.succ_pos _)).trans
    (expansion_fits hb hell he hp)

/-- Any contiguous segment of at most B slots can be read from two words. -/
theorem adjacent_words (hB : 0 < B) (k : ℕ) {j w : ℕ} (hj : j < w) (hw : w ≤ B) :
    (k+j)/B = k/B ∨ (k+j)/B = k/B+1 := by
  have hlow : k/B ≤ (k+j)/B := Nat.div_le_div_right (Nat.le_add_right k j)
  have hhigh : (k+j)/B < k/B+2 := by
    rw [Nat.div_lt_iff_lt_mul hB,add_mul]
    have ht : k < k/B*B + B := Nat.lt_div_mul_add hB
    omega
  omega

theorem expanded_packet_adjacent (hb : 2 ≤ b) (hell : ell = Nat.clog 2 H + 1)
    (he : 64 ≤ ell) (hp : 300000*(slotBits b+6) ≤ ell^4)
    (k : ℕ) {j d : ℕ} (hd : d ≤ packetCap H ell) (hj : j < stride ell * d) :
    (k+j)/lanes b H = k/lanes b H ∨ (k+j)/lanes b H = k/lanes b H+1 :=
  adjacent_words (lanes_pos ..) k hj
    ((Nat.mul_le_mul_left _ hd).trans (expansion_fits hb hell he hp))

/-- A tile has B rows and B columns. The count is for one initialization
sweep and the L bit-swap stages at all physical positions. -/
def tileLoops (P Q B L : ℕ) : ℕ :=
  ∑ _r ∈ range P, ∑ _c ∈ range Q, ∑ _stage ∈ range (L+1), ∑ _w ∈ range B, 1

theorem tileLoops_eq (P Q B L : ℕ) :
    tileLoops P Q B L = P * Q * B * (L+1) := by
  simp [tileLoops,smul_eq_mul]
  ring

def transposeGroup (P A B L : ℕ) : ℕ :=
  2*tileLoops P (chunks A B) B L + tileLoops P (chunks (2*A) B) B L

theorem transposeGroup_le (P A L : ℕ) (hB : 0 < B) :
    transposeGroup P A B L ≤ (P*A + P*B)*(4*(L+1)) := by
  have h1 : chunks A B * B ≤ A+B := chunk_upper A B
  have h2 : chunks (2*A) B * B ≤ 2*(A+B) := by
    calc
      _ ≤ (2*chunks A B)*B := Nat.mul_le_mul_right _ (chunk_two A hB)
      _ = 2*(chunks A B*B) := Nat.mul_assoc .. 
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  rw [transposeGroup,tileLoops_eq,tileLoops_eq]
  calc
    _ = P*(2*(chunks A B*B) + chunks (2*A) B*B)*(L+1) := by ring
    _ ≤ P*(2*(A+B) + 2*(A+B))*(L+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2))
    _ = _ := by ring

def transposeWork (n m W H ell b : ℕ) : ℕ :=
  ∑ i ∈ levels ell, transposeGroup (rowBatches n m W H ell b i)
    (2^i) (lanes b H) (laneExp b H)

theorem transposeWork_le (hm : m = n.sqrt) (hH : H = Nat.log 2 m + 1)
    (hell : ell = Nat.clog 2 H + 1) (he : 64 ≤ ell) (hw : m ≤ W)
    (hb : 2 ≤ b) (hp : 300000*(slotBits b+6) ≤ ell^4) :
    transposeWork n m W H ell b ≤ 8*(volumeFactor b+3)*W*ell^3 := by
  have h1 := batched_volume_le hm hH hell he hw hb
  have h2 : (∑ i ∈ levels ell, rowBatches n m W H ell b i * lanes b H) ≤
      3*W*ell^2 :=
    (batched_height_le hH hell he hw hb hp n).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have h3 := laneExp_le hb (bit_capacity hell he hp) hell
  calc
    _ ≤ ∑ i ∈ levels ell, (rowBatches n m W H ell b i*2^i +
        rowBatches n m W H ell b i*lanes b H) * (4*(laneExp b H+1)) :=
      sum_le_sum fun _ _ => transposeGroup_le _ _ _ (lanes_pos ..)
    _ ≤ (volumeFactor b*W*ell^2+3*W*ell^2)*(8*ell) := by
      rw [← sum_mul,sum_add_distrib]
      exact Nat.mul_le_mul (Nat.add_le_add h1 h2) (by omega)
    _ = _ := by ring

end BSV2.Boundary
