import BSV2.WavePlan

/-! Exact data/table/tape transfer counts of the packed calls. Word
address arithmetic and the static generation of tapes are separate. -/
namespace BSV2.Wave.Program
open Finset Packed FourierData
open Boundary (lanes chunks)
variable {b n S : ℕ} {E : Type} [CommRing E] [Algebra (ZMod b) E]
  {P : Layout S} {D : FourierData (ZMod b) E P} {L : Labels n S} (M : Program D L)

noncomputable section

def layerTraffic (j : Level n) :=
  2 * traffic (M.inputs j) + traffic (back M.outputs j)

def byLayer (j : ℕ) :=
  if hj : j < H n+3 then M.layerTraffic ⟨j,hj⟩ else 0

def localTraffic := chunks P.N (lanes b (H n)) * middleTraffic M.kernel

def combined := ∑ j : Level n, M.layerTraffic j

def moves := M.combined + M.localTraffic

theorem combine_layers : ∑ j ∈ Cost.loop (H n), M.byLayer j = M.combined := by
  rw [Cost.loop, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by rw [byLayer,dite_eq_left j.isLt]

variable [NeZero b]

/-- With the two actual starting arrays and the reverse array supplied,
every primitive replay reports the indicated transfers, for every input. -/
theorem layer_moves (j : Level n) (u v w : Rows b n P) :
    (invoke (M.inputs j) (u j)).moves + (invoke (M.inputs j) (v j)).moves +
      (invoke (back M.outputs j) (w j)).moves = M.layerTraffic j := by
  rw [moves_invoke,moves_invoke,moves_invoke,layerTraffic,two_mul]

theorem local_moves (x y : Strips b (H n) P.N (Slots P n))
    (z : Strips b (H n) P.N (Wide P n)) :
    ∑ d, (middle M.kernel (x d) (y d) (z d)).moves = M.localTraffic := by
  simp [moves_middle,Group,localTraffic]

theorem actual_moves (f g : ℕ → ZMod b) :
    let a := onSmall n f
    let c := onSmall n g
    let u := packRows (P:=P) (send (first L) (Boundary.lanes_pos b (H n)) a)
    let v := packRows (P:=P) (send (first L) (Boundary.lanes_pos b (H n)) c)
    let w := restore (M.partials f g)
    let x := front (first L) M.inputs a
    let y := front (first L) M.inputs c
    (∑ j : Level n, ((invoke (M.inputs j) (u j)).moves + (invoke (M.inputs j) (v j)).moves +
      (invoke (back M.outputs j) (w j)).moves)) +
    (∑ d, (middle M.kernel (x d) (y d) (constants D n d)).moves) = M.moves := by
  dsimp only
  rw [M.local_moves]
  simp only [M.layer_moves,moves,combined]

end
end BSV2.Wave.Program

namespace BSV2.Cost
open Supply Wave Short
variable {n p d L S t k k' c K : ℕ} {D : Design p d n L S} {α : ℝ}

def freqCoeff (b : ℕ) := freqFactor b (12*(5*localConstant+4)+28)

theorem middle_bound (D : Design p d n L S) (hl : Smooth n L)
    (hb : 2 ≤ p^(d+1)) (hN : H n ≤ D.layout.N)
    (U : LocalKernel (PowerVec.ofData D.data) (D.layout.len n))
    (hu : U.gates ≤ localCost (base p) (radix_choice p) (D.layout.len n) D.layout.e) :
    repetitions D (p^(d+1)) * middleTraffic U ≤ freqCoeff (p^(d+1)) * ell n^256 * S := by
  apply all_frequencies hb hN
  apply (mid_le U).trans
  have he := hu.trans (localjob_le D hl (radix_choice p))
  have hh : D.layout.len n * D.layout.e ≤ shortLength D := by
    have hm := short_radius D
    unfold Layout.len
    nlinarith only [hm,Nat.zero_le (D.layout.e * (D.layout.r * (H n+3)))]
  have hz := hh.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=256) (ell_pos n)))
  nlinarith only [he,hz]

theorem scale_load {a : ℕ} (h : k ≤ k') (ha : a*(k+1) ≤ k'+1) (n : ℕ) :
    a*load n k ≤ load n k' := by
  rw [load,← Nat.mul_assoc]
  exact absorb_load n ha h

theorem scale_goal (D : Design p d n L S) (α : ℝ) (j : ℕ) (h : k ≤ k')
    (ha : 80*(k+1) ≤ k'+1) : 80*goal D k α j ≤ goal D k' α j := by
  have hu : (80:ℝ)*load n k ≤ load n k' := by exact_mod_cast scale_load h ha n
  unfold goal
  rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc]
  have he : 0 ≤ profile (H n) α (deficit D.layout.N j) := by unfold profile;positivity
  gcongr

end BSV2.Cost
