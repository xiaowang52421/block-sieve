import BSV2.LunaSpaceVDenseDecodePages
import BSV2.LunaSpaceVDensePhysical

/-! Execute a shear page using only its actual memory words and width. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open RAM Tensor SparseCount BSV2.Appendix.Gen
open BSV2.Appendix.Gen.Emit.Bank
noncomputable section

def runPage (b v K k : ℕ) (m : Mem) (t : ℕ) (x : Fin (2^k) → ZMod b) : Fin (2^k) → ZMod b :=
  let a := address t v K k
  let P := unpack b m a (m (a+span v k)) k
  fun r => P.toNet.run (x ∘ RAM.Tape.cubeCode k) ((RAM.Tape.cubeCode k).symm r)

variable {b G K t : ℕ} [NeZero b] {α : ℝ} {m : Mem} {I : Fin G → Type}
  (U : UniformShear b α) (Q : Pairs I) (z : Tags Q)

theorem runPage_packed (h : U.Present t K (dim Q z) m) (x : Fin (2^dim Q z) → ZMod b) :
    runPage b U.factor K (dim Q z) m t x = (packedTable Q z (U.table _)).toNet.run x := by
  classical
  unfold runPage
  dsimp only
  rw [U.unpack_present h]
  rw [(U.good _).run,(packedTable_good Q z (U.good _)).run]
  funext r
  have hr : (RAM.Tape.cubeCode (dim Q z)).symm r = positions Q z ((localCode Q z).symm r) := by
    simp [positions]
  rw [shearPower,← Equiv.sum_comp (positions Q z),hr]
  simp only [position_order,position,onCube,Function.comp_apply]

theorem runPage_onCube (h : U.Present t K (dim Q z) m) (x : Fin (2^dim Q z) → ZMod b)
    (r : Fin (2^dim Q z)) :
    runPage b U.factor K (dim Q z) m t x r =
      onCube Q z (x ∘ localCode Q z) ((localCode Q z).symm r) := by
  rw [runPage_packed U Q z h,(packedTable_good Q z (U.good _)).run]

theorem runPage_onCube_comp (h : U.Present t K (dim Q z) m) (x : Bits Q z → ZMod b) :
    (runPage b U.factor K (dim Q z) m t (x ∘ (localCode Q z).symm)) ∘ localCode Q z =
      onCube Q z x := by
  funext r
  rw [Function.comp_apply,runPage_onCube U Q z h]
  simp only [Equiv.symm_apply_apply,Function.comp_def]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
