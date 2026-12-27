import BSV2.ShearSource
import BSV2.Shear
import BSV2.AppendixDAGNet
import BSV2.AppendixGridAction

/-! Relabel an actual width-specific shear listing onto a physical pairing cube. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Finset SparseCount Tensor
open BSV2.Appendix.Gen
noncomputable section
variable {b G : ℕ} {I : Fin G → Type} (Q : Pairs I) (z : Tags Q)

def cubeTable (T : ShearTable (ZMod b) (dim Q z)) :
    DAG (ZMod b) (Bits Q z) (Bits Q z) :=
  (T.pre (some ∘ (cubeEquiv Q z).symm)).post (cubeEquiv Q z)

theorem cubeTable_count (T : ShearTable (ZMod b) (dim Q z)) :
    (cubeTable Q z T).count = T.count := rfl

theorem cubeTable_good {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) :
    (cubeTable Q z T).Good (onCube Q z) := by
  classical
  have h' := (h.input (cubeEquiv Q z).symm).post (cubeEquiv Q z)
  apply h'.congr
  intro v y
  rw [shearPower, ← Equiv.sum_comp (cubeEquiv Q z)]
  refine sum_congr rfl fun x _ => ?_
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  have he : (∀ i, cubeEquiv Q z y i ≤ cubeEquiv Q z x i) ↔ ∀ i, y i ≤ x i :=
    (coord_order Q z x y).symm
  simp only [he]

def lowerCube (v : Bits Q z → ZMod b) (y : Bits Q z) :=
  ∑ x : Bits Q z, if ∀ i, x i ≤ y i then v x else 0

theorem cube_pair (x y : Bits Q z → ZMod b) :
    BSV2.pairing (onCube Q z x) y = BSV2.pairing x (lowerCube Q z y) := by
  classical
  unfold BSV2.pairing onCube lowerCube
  simp only [sum_mul,mul_sum,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [sum_comm]

def cubeReverse (T : ShearTable (ZMod b) (dim Q z)) :
    Net (ZMod b) (Bits Q z) (Bits Q z) := (cubeTable Q z T).toNet.transpose

theorem cubeReverse_size (T : ShearTable (ZMod b) (dim Q z)) :
    (cubeReverse Q z T).size = 2*T.count + 2^(dim Q z) := by
  rw [cubeReverse,Net.transpose_size,DAG.size_toNet,cubeTable_count,cube_card]

theorem cubeReverse_run {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) : (cubeReverse Q z T).run = lowerCube Q z := by
  classical
  funext y
  apply pairing_ext
  intro x
  unfold cubeReverse
  rw [← Net.transpose_pair,(cubeTable_good Q z h).run]
  exact cube_pair Q z x y

theorem cube_feasible {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) : Feasible (onCube (R:=ZMod b) Q z) T.count :=
  ⟨(cubeTable Q z T).toNet,(cubeTable_good Q z h).run,
    (DAG.size_toNet _).trans_le (cubeTable_count Q z T).le⟩

theorem reverse_feasible {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) :
    Feasible (lowerCube (b:=b) Q z) (2*T.count + 2^(dim Q z)) :=
  ⟨cubeReverse Q z T,cubeReverse_run Q z h,(cubeReverse_size Q z T).le⟩

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
