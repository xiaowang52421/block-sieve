import BSV2.LunaSpaceVDenseCube

/-! Put the relabelled listing in the actual mixed-radix block order. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Finset SparseCount Tensor BSV2.Appendix.Gen RAM.Planes
noncomputable section
variable {b G L : ℕ} {I : Fin G → Type} (Q : Pairs I) (z : Tags Q)

def packedTable (T : ShearTable (ZMod b) (dim Q z)) :
    DAG (ZMod b) (Fin (2^dim Q z)) (Fin (2^dim Q z)) :=
  ((cubeTable Q z T).pre (some ∘ localCode Q z)).post (localCode Q z).symm

theorem packedTable_count (T : ShearTable (ZMod b) (dim Q z)) :
    (packedTable Q z T).count = T.count := rfl

theorem packedTable_good {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) :
    (packedTable Q z T).Good (fun x r => onCube Q z (x ∘ localCode Q z)
      ((localCode Q z).symm r)) :=
  ((cubeTable_good Q z h).input (localCode Q z)).post (localCode Q z).symm

def packedReverse (T : ShearTable (ZMod b) (dim Q z)) :
    Net (ZMod b) (Fin (2^dim Q z)) (Fin (2^dim Q z)) :=
  ((cubeReverse Q z T).pre (some ∘ localCode Q z)).post (localCode Q z).symm

theorem packedReverse_size (T : ShearTable (ZMod b) (dim Q z)) :
    (packedReverse Q z T).size = 2*T.count + 2^(dim Q z) := by
  rw [packedReverse,Net.size_post,Net.size_pre,cubeReverse_size]

theorem packed_forward_answer {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) (x : Address I → V b L) (l : Fin L)
    (r : Fin (2^dim Q z)) :
    (packedTable Q z T).toNet.run
      (fun s => x (SparseCount.decode Q z ((localCode Q z).symm s)) l) r =
      answer Q z false x ((localCode Q z).symm r) l := by
  rw [(packedTable_good Q z h).run]
  simp only [onCube,Function.comp_apply,Equiv.symm_apply_apply,answer,Bool.false_eq_true,ite_false]

theorem packed_reverse_answer {T : ShearTable (ZMod b) (dim Q z)}
    (h : T.Good (shearPower (dim Q z))) (x : Address I → V b L) (l : Fin L)
    (r : Fin (2^dim Q z)) :
    (packedReverse Q z T).run
      (fun s => x (SparseCount.decode Q z ((localCode Q z).symm s)) l) r =
      answer Q z true x ((localCode Q z).symm r) l := by
  rw [packedReverse,Net.run_post,Net.run_pre,cubeReverse_run Q z h]
  simp only [lowerCube,wires,Function.comp_apply,Equiv.symm_apply_apply,read_some,answer,ite_true]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
