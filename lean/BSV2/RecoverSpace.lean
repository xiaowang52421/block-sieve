import BSV2.RecoverAdd

/-! Fixed offsets after preparation. Blocks 0 through 4 hold the
reduction table, small differences and both tails. Blocks 5 and 6
are the two output vectors. Blocks 7 through 13 are reused. -/
namespace BSV2.RAM.Recovery
open Packets
open Prefix (capacity)
open Preparation (bottom top limitAddr)
open Lookup (tagsAt endTags)
variable {n b S B i j k : ℕ}

def low (n : ℕ) := bottom (scratch n) n
def high (n : ℕ) := top (scratch n) n
def first (n S : ℕ) := tagsAt (scratch n) n S
def last (n S : ℕ) := first n S+n.sqrt
def gap (n : ℕ) := (n+2)^4
def block (n i : ℕ) := limitAddr (scratch n) n+i*gap n

theorem origin (n : ℕ) : block n 0 = limitAddr (scratch n) n := by simp [block]
theorem end_low (n : ℕ) : low n+Factors.span n=high n := rfl
theorem end_high (n : ℕ) : high n+Factors.span n=block n 0 := (origin n).symm
theorem before_low (n : ℕ) : scratch n ≤ low n := Nat.le_add_right ..
theorem before_high (n : ℕ) : low n ≤ high n := Nat.le_add_right ..
theorem before_blocks (n : ℕ) : high n ≤ block n 0 := by
  rw [← end_high]; omega
theorem before_scratch (n : ℕ) : scratch n ≤ block n 0 :=
  (before_low n).trans ((before_high n).trans (before_blocks n))

theorem block_mono (n : ℕ) (h : i≤j) : block n i ≤ block n j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem block_room (n : ℕ) (h : i<j) : block n i + gap n ≤ block n j := by
  rw [show block n i + gap n=block n (i+1) by unfold block; ring]
  exact block_mono n h

theorem gap_basic (n : ℕ) : n+1 ≤ gap n ∧ capacity n ≤ gap n := by
  have h : capacity n ≤ (n+2)^2 := by unfold capacity; nlinarith
  have hu : n+1 ≤ capacity n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hl : (n+2)^2 ≤ gap n := Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem gap_vec (n : ℕ) (h : i<j) : block n i+n.sqrt < block n j := by
  have := block_room n h
  have := gap_basic n
  have := Nat.sqrt_le_self n
  omega

theorem gap_table (n : ℕ) (h : i<j) : block n i+capacity n ≤ block n j :=
  (Nat.add_le_add_left (gap_basic n).2 _).trans (block_room n h)

theorem blocks_fit (hw : (n+2)^50 ≤ B) : block n 14 ≤ B := by
  have hu := Nat.sqrt_le_self n
  have h : (n+2)^(10+4) ≤ B :=
    (Nat.pow_le_pow_right (by omega) (by decide : 10+4≤50)).trans hw
  have hp := Nat.mul_le_mul_right ((n+2)^4) (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 10)
  rw [← pow_add] at hp
  unfold block gap limitAddr top bottom scratch Lookup.total Lookup.reserved Factors.span Factors.stride
  nlinarith only [hp,h,hu,Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4)]

structure Space (n b S B : ℕ) : Prop extends Scale n b B where
  small : 32 ≤ S
  upper : S ≤ n.sqrt
  room : block n 14 ≤ B

namespace Space
variable (z : Space n b S B)
include z

def labels := Grid.labels n S z.small z.upper

theorem tags : first n S+n.sqrt = last n S ∧ last n S+n.sqrt ≤ low n := by
  have he : endTags (scratch n) n S ≤ low n := by
    rw [Lookup.end_eq]
    exact Nat.add_le_add_left ((Lookup.reserved_le z.upper).trans (Nat.le_add_right ..)) _
  exact ⟨rfl,he⟩

theorem addr (h : i≤14) : block n i≤B := (block_mono n h).trans z.room

theorem vec (h : i<14) : block n i+n.sqrt+1≤B := (gap_vec n h).trans_le z.room

theorem table (h : i<14) : block n i+capacity n≤B := (gap_table n h).trans z.room

theorem scratch_fit : block n 13 + scratchSize n ≤ block n 14 := by
  have he := z.large.high.trans z.toScale.limits.1
  have h : 1000 ≤ (n+2)^2 := by nlinarith
  have hp := Nat.mul_le_mul_right ((n+2)^2) h
  rw [← pow_add] at hp
  exact (Nat.add_le_add_left ((scratch_le n).trans hp) _).trans
    (block_room n (by decide : 13<14))

theorem scratch_room : block n 13 + scratchSize n ≤ B := z.scratch_fit.trans z.room

theorem reduce_room (h : 0 < i) : block n 0 + Bundle.limit n ≤ block n i :=
  (Nat.add_le_add_left z.large.table_size _).trans (gap_vec n h).le

end Space
end BSV2.RAM.Recovery
