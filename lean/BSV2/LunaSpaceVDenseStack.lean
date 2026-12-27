import BSV2.LunaSpaceVDensePhysical
import BSV2.AppendixDAGStack
import BSV2.AppendixDAGNet

/-! Stack the specified physical cube listings, sharing the original input. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount BSV2.Appendix.Gen
noncomputable section
variable {b G m : ℕ} {I : Fin G → Type} (Q : Pairs I) (z : Fin m → Tags Q)
  (T : ∀ k, ShearTable (ZMod b) k)

def tile (i : Fin m) : DAG (ZMod b) (Address I) (Fin (2^dim Q (z i))) :=
  (packedTable Q (z i) (T _)).pre
    (some ∘ fun r => SparseCount.decode Q (z i) ((localCode Q (z i)).symm r))

theorem tile_good (h : ∀ k, (T k).Good (shearPower k)) (i : Fin m) :
    (tile Q z T i).Good (fun x r => onCube Q (z i) (fun v => x (SparseCount.decode Q (z i) v))
      ((localCode Q (z i)).symm r)) := by
  apply ((packedTable_good Q (z i) (h _)).pre _).congr
  intro x r
  simp only [onCube,Function.comp_apply,wires,read_some,Equiv.symm_apply_apply]

def stackTable : DAG (ZMod b) (Address I) (Σ i : Fin m, Fin (2^dim Q (z i))) :=
  DAG.stack (tile Q z T)

theorem stackTable_count : (stackTable Q z T).count = ∑ i, (T (dim Q (z i))).count := rfl

theorem stackTable_good (h : ∀ k, (T k).Good (shearPower k)) :
    (stackTable Q z T).Good (fun x o => onCube Q (z o.1)
      (fun v => x (SparseCount.decode Q (z o.1) v)) ((localCode Q (z o.1)).symm o.2)) :=
  DAG.Good.stack (tile_good Q z T h)

def stackReverse : Net (ZMod b) (Σ i : Fin m, Fin (2^dim Q (z i))) (Address I) :=
  (stackTable Q z T).toNet.transpose

theorem stackReverse_size : (stackReverse Q z T).size =
    2*(∑ i, (T (dim Q (z i))).count) + ∑ i, 2^dim Q (z i) := by
  classical
  rw [stackReverse,Net.transpose_size,DAG.size_toNet,stackTable_count,Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem stackReverse_pair [∀ i, Fintype (I i)]
    (h : ∀ k, (T k).Good (shearPower k)) (x : Address I → ZMod b)
    (y : (Σ i : Fin m, Fin (2^dim Q (z i))) → ZMod b) :
    BSV2.pairing (fun o => onCube Q (z o.1) (fun v => x (SparseCount.decode Q (z o.1) v))
      ((localCode Q (z o.1)).symm o.2)) y = BSV2.pairing x ((stackReverse Q z T).run y) := by
  classical
  rw [stackReverse,← Net.transpose_pair,(stackTable_good Q z T h).run]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
