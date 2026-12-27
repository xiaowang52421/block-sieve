import BSV2.LunaSectionGridPadPieces
import BSV2.LunaSectionGridPadBounds

/-! Reuse the unpadded bounds after adding an idle layer only when the
program is empty. No separate bounds record is needed. -/
namespace BSV2.RAM.GridRun.Input
open Cost Filter Polynomial AdjoinRoot Tensor
noncomputable section
variable {p d : ℕ} {K : ℝ} {k L : ℕ} {x : Input p d}
  {ps : List (Piece x.I (AdjoinRoot x.Q))}

theorem UnpaddedBounds.of_pieces1
    (axes : x.G ≤ H x.n)
    (volume : Real.log (x.N:ℝ) ≤ K * (H x.n:ℝ))
    (groups : Real.log (x.r:ℝ) ≤ K * (ell x.n:ℝ)^k)
    (budget : Real.log ((x.U:ℝ)+1) + Real.log ((L:ℝ)+1) ≤
      K * (ell x.n:ℝ) * Real.log ((ell x.n:ℝ)+1))
    (many : 2^(ell x.n ^ 8) ≤ x.r)
    (alphabet : ∀ i, Fintype.card (x.I i) ≤ (L+2)^k)
    (program : ps.length ≤ ell x.n ^ k)
    (height : x.h ≤ H x.n)
    (support : x.support.card*2^x.h ≤ x.N) :
    UnpaddedBounds K k L x (Tensor.pieces1 ps) :=
  ⟨axes, volume, groups, budget, many, alphabet,
    Tensor.pieces1_length_le program (Nat.pow_pos (ell_pos _)),
    Tensor.pieces1_ne_nil ps, height, support⟩

/-- The padded numerical contract also covers a program of length zero. -/
theorem padGrid_size1 (K : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (x : Input p d) (L : ℕ)
      (ps : List (Piece x.I (AdjoinRoot x.Q))), x.n = n →
      (∀ i, Nonempty (x.I i)) → UnpaddedBounds K k L x (Tensor.pieces1 ps) →
      (x.padGrid (Tensor.pieces1 ps)).Size (A+1) (A+1) := by
  obtain ⟨A,hA⟩ := padGrid_size (p:=p) (d:=d) K k hK
  refine ⟨A, ?_⟩
  filter_upwards [hA] with n hn
  intro x L ps hx hi s
  exact hn x L (Tensor.pieces1 ps) hx hi s

end
end BSV2.RAM.GridRun.Input