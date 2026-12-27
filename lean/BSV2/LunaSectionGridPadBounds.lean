import BSV2.LunaSectionGridPadInput
import BSV2.LunaSectionGridInputLog

/-! The unpadded hypotheses imply the numerical contract of the actual
singleton-padded input. The local table and its support are not generated
by these bounds. -/
namespace BSV2.RAM.GridRun.Input
open Cost Filter Polynomial AdjoinRoot Tensor
noncomputable section
variable {p d : ℕ}

structure UnpaddedBounds (K : ℝ) (k L : ℕ) (x : Input p d)
    (ps : List (Piece x.I (AdjoinRoot x.Q))) : Prop where
  axes : x.G ≤ H x.n
  volume : Real.log (x.N:ℝ) ≤ K * (H x.n:ℝ)
  groups : Real.log (x.r:ℝ) ≤ K * (ell x.n:ℝ)^k
  budget : Real.log ((x.U:ℝ)+1) + Real.log ((L:ℝ)+1) ≤
    K * (ell x.n:ℝ) * Real.log ((ell x.n:ℝ)+1)
  many : 2^(ell x.n ^ 8) ≤ x.r
  alphabet : ∀ i, Fintype.card (x.I i) ≤ (L+2)^k
  program : ps.length ≤ ell x.n ^ k
  nonempty : ps ≠ []
  height : x.h ≤ H x.n
  support : x.support.card*2^x.h ≤ x.N

theorem UnpaddedBounds.realBounds {K : ℝ} {k L : ℕ} {x : Input p d}
    {ps : List (Piece x.I (AdjoinRoot x.Q))}
    (s : UnpaddedBounds K k L x ps) [∀ i, Nonempty (x.I i)] :
    RealBounds K k L (x.padGrid ps) := by
  refine ⟨?_, s.groups, s.budget, s.many, ?_, ?_, padGrid_arity x ps,
    padGrid_stride x ps, ?_, s.program, List.length_pos_of_ne_nil s.nonempty,
    s.height, ?_⟩
  · rw [padGrid_N]
    exact s.volume
  · exact ⟨Nat.clog 2 x.G, rfl⟩
  · exact SparseCount.padded_le (H_pos _) s.axes
  · change max x.axisMax 1 ≤ (L+2)^k
    exact max_le (axisMax_le s.alphabet) (Nat.pow_pos (by omega))
  · change (x.padGrid ps).support.card * 2^x.h ≤ (x.padGrid ps).N
    rw [padGrid_support_card, padGrid_N]
    exact s.support

/-- A fixed exponent and threshold work for every unpadded input in the
family, with all technical dimensions supplied by padGrid. -/
theorem padGrid_size (K : ℝ) (k : ℕ) (hK : 0 ≤ K) :
    ∃ A : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (x : Input p d) (L : ℕ)
      (ps : List (Piece x.I (AdjoinRoot x.Q))), x.n = n →
      (∀ i, Nonempty (x.I i)) → UnpaddedBounds K k L x ps →
      (x.padGrid ps).Size (A+1) (A+1) := by
  obtain ⟨A,hA⟩ := real_paper_size (p:=p) (d:=d) K k hK
  refine ⟨A, ?_⟩
  filter_upwards [hA] with n hn
  intro x L ps hx hi s
  let : ∀ i, Nonempty (x.I i) := hi
  exact hn (x.padGrid ps) L hx s.realBounds

end
end BSV2.RAM.GridRun.Input