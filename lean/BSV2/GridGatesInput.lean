import BSV2.GridGatesScalar
import BSV2.LunaRateScalar
import BSV2.LunaSpaceScalarZMod
import BSV2.LunaSpaceVDenseGenerated

/-! Gate bounds for all scalar copies on the original axes. The shear count controls the scan and the rank controls all monomial factors. -/
namespace BSV2.RAM.GridRun
open SparseCount Coding Row Finset Tensor Tensor.Padding
open Boundary (lanes chunks)
open Appendix.Gen.Emit.Bank Cost Filter
noncomputable section
variable {g p ν b e r h L n t k : ℕ} {α K : ℝ} {I : Fin g → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

open Appendix.Gen.Emit.Grid.Listed
variable [Fact p.Prime] [NeZero (p^(ν+1))]

def scalarExponent (k : ℕ) := SparseCount.exponent (k+133+2) k

def gateCost (x : Input p ν) (α : ℝ) (a : ℕ) :=
  (((a+1)*ell x.n^a:ℕ):ℝ)*x.U*x.r*x.N*Cost.profile (H x.n) α x.h

theorem gates_of_bounds (U : GeneratedShear (p^(ν+1)) α)
    (x : Input p ν) (ps : List (Piece x.I (AdjoinRoot x.Q)))
    (B : PowerVec (ZMod (p^(ν+1))) (AdjoinRoot x.Q) x.U)
    (h : x.UnpaddedBounds K k L (pieces1 ps)) (s : Input.ScalarBounds α k L x ps)
    (hf : U.factor ≤ ell x.n) :
    Both x.r (B.expandMatrix (product (chain ps))) x.support
      (gateCost x α (scalarExponent k)) := by
  have hc := cheapScale_primePower B (Nat.succ_pos _) s.env.rank s.env.known s.rank
  have hf' := hf.trans (Nat.le_self_pow (by decide : (133:ℕ) ≠ 0) _)
  have hu : KernelLaw (padded x.G) (ell x.n^133) α (fun j => (U.table j).count) := by
    intro j _
    exact (U.count j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hf') (by positivity)) (by positivity))
  have hq : 90 ≤ k+133 := by omega
  have hlen : (pieces1 ps).length * ell x.n^133 ≤ ell x.n^(k+133) := by
    rw [pow_add (ell x.n) k 133]
    exact Nat.mul_le_mul_right _ s.length
  have ht := actual_grid_any (h:=x.h) (L:=L) B s.env hq le_rfl hc
    (generated_hasShear U) hu (pieces1 ps) hlen s.large x.support
  have hs := grid_bound_any B (pieces1 ps) s.env hq h.height s.large s.rank s.budget
    x.support h.support s.slot s.length le_rfl
  rw [chain_pieces1] at ht
  apply scalar_of_packed ht _ hs
  unfold fee transform
  dsimp only
  rw [volume (padded_cover x.G)]
  exact Nat.le_add_right ..

end

end BSV2.RAM.GridRun
