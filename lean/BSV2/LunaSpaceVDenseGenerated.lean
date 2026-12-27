import BSV2.ShearListing
import BSV2.Dense

/-! A single actual width-indexed generator supplies the dense-work estimates. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount _root_.BSV2.Row BSV2.Appendix.Gen.Emit.Bank
noncomputable section
variable {b G e ell q : ℕ} [NeZero b] {α : ℝ} {E : Type}
  [CommRing E] [Algebra (ZMod b) E] {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem generated_hasShear (U : GeneratedShear b α) :
    HasShear (ZMod b) G (fun j => (U.table j).count) :=
  fun j _ => (U.good j).feasible

theorem generated_kernelLaw (U : GeneratedShear b α) :
    KernelLaw G U.factor α (fun j => (U.table j).count) :=
  fun j _ => U.count j

theorem generated_dense (U : GeneratedShear b α) (B : PowerVec (ZMod b) E e)
    (hB : CheapScale B U.factor) (ha : 0 ≤ α) (ps : List (Piece I E))
    (hl : ps.length*U.factor ≤ ell^q) :
    Dense B (chain ps) (denseCap e ell q α) :=
  dense_all B hB (generated_hasShear U) (generated_kernelLaw U) ha ps hl

theorem generated_scan (U : GeneratedShear b α) (B : PowerVec (ZMod b) E e)
    (hB : CheapScale B U.factor) (ha : 0 ≤ α) (ps : List (Piece I E))
    (hl : ps.length*U.factor ≤ ell^q) :
    Scannable (B.expandMatrix (product (chain ps))) (bound e ell q α) ∧
    Scannable (B.expandMatrix (product (chain ps))).transpose (bound e ell q α) :=
  ⟨scan_cost B _ (generated_dense U B hB ha ps hl),
   scan_cost_transpose B _ (generated_dense U B hB ha ps hl)⟩

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
