import BSV2.LunaSectionGridPadPiecesBounds
import BSV2.LunaScaleGenericBounds

/-! Numerical hypotheses for the general padded tensor theorem. -/
namespace BSV2.RAM.GridRun.Input
open Cost Filter Polynomial AdjoinRoot Tensor
noncomputable section

variable {p ν : ℕ}

/-- The numerical interface for applying the sparse grid estimates to the
actual program, including the idle layer for an empty program. -/
structure ScalarBounds (α : ℝ) (k L : ℕ) (x : Input p ν)
    (ps : List (Piece x.I (AdjoinRoot x.Q))) : Prop where
  env : Tensor.Environment (SparseCount.padded x.G) p (H x.n) (ell x.n)
    (p^(ν+1)) x.r x.U α
  large : SparseCount.Large (H x.n) (ell x.n) (pieces1 ps).length 2
  rank : x.U ≤ 2^(7*ell x.n^3)
  budget : L+1 ≤ 2^(ell x.n^3)
  slot : Boundary.slotBits (p^(ν+1)) ≤ ell x.n
  length : (pieces1 ps).length ≤ ell x.n^k

/-- The thresholds are uniform in the input, its program and its local
alphabet parameter L. The positive quotient degree supplies the rank required
by the grid theorem. -/
theorem scalar_bounds_eventually (hp : p.Prime) (α K : ℝ) (k : ℕ)
    (hl : (1:ℝ)/2 ≤ α) (hu : α ≤ 1) (hK : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Input p ν) (L : ℕ)
      (ps : List (Piece x.I (AdjoinRoot x.Q))), x.n = n →
      (∀ i, Nonempty (x.I i)) → 1 ≤ x.U →
      UnpaddedBounds K k L x (pieces1 ps) → ScalarBounds α k L x ps := by
  obtain ⟨A, hA⟩ := real_paper_bounds (p:=p) (d:=ν) K k hK
  filter_upwards [hA, Cost.ell_to_top.eventually (eventually_ge_atTop A),
    Cost.ell_to_top.eventually (eventually_ge_atTop 16000),
    Cost.ell_to_top.eventually (eventually_ge_atTop (Boundary.slotBits (p^(ν+1)))),
    SparseCount.large_eventually k 2] with n hn hAn he hb hlarge
  intro x L ps hx hi hr hs
  subst n
  let : ∀ i, Nonempty (x.I i) := hi
  have hbudget : (x.U+1)*(L+1) ≤ 2^(A*ell x.n^2) :=
    (hn (x.padGrid (pieces1 ps)) L rfl hs.realBounds).budget
  have hpower : 2^(A*ell x.n^2) ≤ (2:ℕ)^(ell x.n^3) :=
    Nat.pow_le_pow_right (by decide) (calc
      A*ell x.n^2 ≤ ell x.n * ell x.n^2 := Nat.mul_le_mul_right _ hAn
      _ = ell x.n^3 := by ring)
  have htotal := hbudget.trans hpower
  have hU : x.U ≤ 2^(ell x.n^3) :=
    (show x.U ≤ (x.U+1)*(L+1) by
      calc
        x.U ≤ x.U+1 := by omega
        _ = (x.U+1)*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)).trans htotal
  refine ⟨?_, hlarge _ hs.program, ?_, ?_, hb, hs.program⟩
  · exact Tensor.Padding.padded_env hp (Cost.H_pos _) hs.axes hu hl he
      (Cost.height_lt _) hr hs.many
      ((hp.two_le).trans (Nat.le_self_pow (by omega) _))
  · exact hU.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · calc
      L+1 = 1*(L+1) := by simp
      _ ≤ (x.U+1)*(L+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := htotal

end
end BSV2.RAM.GridRun.Input
