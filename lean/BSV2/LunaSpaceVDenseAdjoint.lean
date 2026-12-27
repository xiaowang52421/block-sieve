import BSV2.LunaSpaceVDenseGlobal
import BSV2.LunaSpaceVDenseMatrix

/-! Identify the adjoint on the original addresses cube by cube. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount
noncomputable section
variable {b G m : ℕ} {I : Fin G → Type} (Q : Pairs I) (z : Fin m → Tags Q)

def globalLower (x : Address I → ZMod b) (a : Address I) : ZMod b := by
  classical
  let y := cubes Q a
  exact if y.1 ∈ Set.range z then lowerCube Q y.1 (fun v => x (SparseCount.decode Q y.1 v)) y.2 else 0

theorem globalAction_decode (x : Address I → ZMod b) (q : Tags Q) (v : Bits Q q) :
    globalAction Q z x (SparseCount.decode Q q v) = by
      classical
      exact if q ∈ Set.range z then onCube Q q (fun u => x (SparseCount.decode Q q u)) v else 0 := by
  classical
  unfold globalAction SparseCount.decode
  rw [Equiv.apply_symm_apply]

theorem globalLower_decode (x : Address I → ZMod b) (q : Tags Q) (v : Bits Q q) :
    globalLower Q z x (SparseCount.decode Q q v) = by
      classical
      exact if q ∈ Set.range z then lowerCube Q q (fun u => x (SparseCount.decode Q q u)) v else 0 := by
  classical
  unfold globalLower SparseCount.decode
  rw [Equiv.apply_symm_apply]

variable [∀ i, Fintype (I i)]

theorem globalAction_pair (x y : Address I → ZMod b) :
    BSV2.pairing (globalAction Q z x) y = BSV2.pairing x (globalLower Q z y) := by
  classical
  unfold BSV2.pairing
  calc
    _ = ∑ q : Tags Q, ∑ v : Bits Q q,
        globalAction Q z x (SparseCount.decode Q q v) * y (SparseCount.decode Q q v) := by
          rw [← (cubes Q).symm.sum_comp, Fintype.sum_sigma]
          rfl
    _ = ∑ q : Tags Q, ∑ v : Bits Q q,
        x (SparseCount.decode Q q v) * globalLower Q z y (SparseCount.decode Q q v) := by
          apply Finset.sum_congr rfl
          intro q _
          simp only [globalAction_decode,globalLower_decode]
          by_cases h : q ∈ Set.range z
          · simp only [h,ite_true]
            exact cube_pair Q q (fun u => x (SparseCount.decode Q q u))
              (fun u => y (SparseCount.decode Q q u))
          · simp only [h,ite_false,zero_mul,mul_zero]
    _ = _ := by
      rw [← (cubes Q).symm.sum_comp, Fintype.sum_sigma]
      rfl

theorem globalReverse_run (T : ∀ k, ShearTable (ZMod b) k)
    (h : ∀ k, (T k).Good (shearPower k)) : (globalReverse Q z T).run = globalLower Q z := by
  classical
  funext y
  apply pairing_ext
  intro x
  rw [← globalReverse_pair Q z T h x y,globalAction_pair]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
