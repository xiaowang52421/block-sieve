import BSV2.Uniform
import BSV2.Boundary
import BSV2.Tiles
import BSV2.Prepare

/-! Packing, address generation, and boundary charges. Use the same parameters as the
arithmetic sections. The counts below refer to the indicated loops. -/
namespace BSV2.Cost
open Finset Filter Supply
open Boundary (lanes slotBits chunks laneExp)
variable {b p d n L S k K c q u l : ℕ}

theorem load_mono (h : c ≤ k) (n : ℕ) : load n c ≤ load n k :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (ell_power n h)

theorem absorb_load (n : ℕ) (hc : c ≤ k+1) (hq : q ≤ k) :
    c * ell n ^ q ≤ load n k := Nat.mul_le_mul hc (ell_power n hq)

theorem load_linear (n : ℕ) (hc : c ≤ k+1) : c ≤ load n k :=
  hc.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (ell_pos _)))

theorem chunk_double {x B : ℕ} (h : B ≤ x) : chunks x B * B ≤ 2*x :=
  (Boundary.chunk_upper x _).trans (by omega)

/-- Both axes of the block transpose are large. -/
theorem packed_tile {r N B : ℕ} (hr : B ≤ r) (hN : B ≤ N)
    {s : ℕ} (hs : H n ≤ s*B) (hl : l ≤ ell n) :
    H n * Boundary.tileLoops (chunks r B) (chunks N B) B l ≤
      8*s*r*N*ell n := by
  have h2 := ell_pos n
  rw [Boundary.tileLoops_eq]
  calc
    _ ≤ (s*B)*(chunks r B*chunks N B*B*(2*ell n)) :=
      Nat.mul_le_mul hs (Nat.mul_le_mul_left _ (by omega))
    _ = 2*s*(chunks r B * B)*(chunks N B * B)*ell n := by ring
    _ ≤ 2*s*(2*r)*(2*N)*ell n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (chunk_double hr))
        (chunk_double hN))
    _ = _ := by ring

section Fixed
variable (D : Design p d n L S)

def rowWidth (n b : ℕ) := lanes b (H n)

def changeAxis (b : ℕ) :=
  let B := rowWidth n b
  6 * D.layout.e * (H n + 3) * Boundary.tileLoops
    (chunks D.layout.r B) (chunks D.layout.N B) B (laneExp b (H n))

theorem padded_rows : H n ≤ D.layout.r := by
  refine le_trans ?_ D.manyRows
  exact (height_lt _).le.trans (Nat.pow_le_pow_right (by decide) (ell_linear _ (by decide)))

theorem changeAxis_le (hb : 2 ≤ b) (hw : 8*slotBits b ≤ H n)
    (hN : H n ≤ D.layout.N) :
    changeAxis D b ≤ 101376*slotBits b*ell n*S := by
  have hB := Boundary.lanes_le_height hb hw
  have ht := packed_tile (hB.trans (padded_rows D)) (hB.trans hN) (Boundary.lanes_lower hb (H n))
    (Boundary.laneExp_le hb hw (show ell n = Nat.clog 2 (H n) + 1 from rfl))
  let T := Boundary.tileLoops (chunks D.layout.r (lanes b (H n)))
    (chunks D.layout.N (lanes b (H n))) (lanes b (H n)) (laneExp b (H n))
  have hp := H_pos n
  change 6*D.layout.e*(H n+3)*T ≤ _
  calc
    _ ≤ 6*D.layout.e*(4*H n)*T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 24 * D.layout.e * (H n*T) := by ring
    _ ≤ 24 * D.layout.e * (8*(16*slotBits b)*D.layout.r*D.layout.N*ell n) :=
      Nat.mul_le_mul_left _ ht
    _ = 3072*slotBits b*ell n*(D.layout.e*D.layout.r*D.layout.N) := by ring
    _ ≤ 3072*slotBits b*ell n*(33*S) := Nat.mul_le_mul_left _ D.lengthHi
    _ = _ := by ring

theorem long_enough (hl : Smooth n L) (hr : Resolution n S)
    (hready : ∀ p' d' L' S' (D' : Design p' d' n L' S'), Resolution n S' → Smooth n L' →
       2^(1*ell n^8) ≤ D'.layout.N) : H n ≤ D.layout.N := by
  refine (height_lt n).le.trans ((Nat.pow_le_pow_right (by decide) ?_).trans
    (hready p d L S D hr hl))
  simpa using ell_linear n (show 1 ≤ 8 by decide)

end Fixed

def boundaryAllowance (n S b lam C D : ℕ) (hl : lam = 2 ∨ lam = 3) :=
  Boundary.total n n.sqrt (width n S) (H n) (ell n) b lam C D hl

theorem boundary_le {C D lam : ℕ} (hb : 2 ≤ b) (hl : lam=2 ∨ lam=3)
    (hn : Boundary.cutoff b D ≤ n) (hs : Resolution n S) :
    boundaryAllowance n S b lam C D hl ≤ Boundary.factor b C * ell n^34 * width n S := by
  rw [Nat.mul_right_comm]
  exact Boundary.total_of_large_n C hb hl hn
    (width_ge (by have := hs.1; omega) hs.2.1)

theorem boundary_fits {C D lam : ℕ} (hb : 2 ≤ b) (hl : lam=2 ∨ lam=3)
    (hn : Boundary.cutoff b D ≤ n) (hs : Resolution n S) (hk : 34 ≤ k)
    (hc : Boundary.factor b C ≤ k+1) :
    boundaryAllowance n S b lam C D hl ≤ load n k * width n S :=
  (boundary_le hb hl hn hs).trans (Nat.mul_le_mul_right _ (absorb_load _ hc hk))

end BSV2.Cost

