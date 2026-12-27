import BSV2.LunaSpaceVDenseStack

/-! Route a stack of concrete cube listings back to the original addresses. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount BSV2.Appendix.Gen
noncomputable section
variable {b G m : ℕ} {I : Fin G → Type} (Q : Pairs I) (z : Fin m → Tags Q)
  (T : ∀ k, ShearTable (ZMod b) k)

def dest (o : Σ i : Fin m, Fin (2^dim Q (z i))) : Address I :=
  SparseCount.decode Q (z o.1) ((localCode Q (z o.1)).symm o.2)

def lookup (a : Address I) : Option (Σ i : Fin m, Fin (2^dim Q (z i))) := by
  classical
  exact if h : ∃ o, dest Q z o = a then some (Classical.choose h) else none

def globalAction (x : Address I → ZMod b) (a : Address I) : ZMod b := by
  classical
  let y := cubes Q a
  exact if y.1 ∈ Set.range z then onCube Q y.1 (fun v => x (SparseCount.decode Q y.1 v)) y.2 else 0

theorem globalAction_dest (x : Address I → ZMod b)
    (o : Σ i : Fin m, Fin (2^dim Q (z i))) :
    globalAction Q z x (dest Q z o) = onCube Q (z o.1)
      (fun v => x (SparseCount.decode Q (z o.1) v)) ((localCode Q (z o.1)).symm o.2) := by
  classical
  have h : cubes Q (dest Q z o) = ⟨z o.1, (localCode Q (z o.1)).symm o.2⟩ :=
    (cubes Q).apply_symm_apply _
  unfold globalAction
  rw [h]
  simp only [show z o.1 ∈ Set.range z from ⟨o.1,rfl⟩,ite_true]

theorem dest_covers {a : Address I} (h : (cubes Q a).1 ∈ Set.range z) :
    ∃ o, dest Q z o = a := by
  classical
  obtain ⟨i, hi⟩ := h
  let v : Bits Q (z i) := cast (congrArg (Bits Q) hi.symm) (cubes Q a).2
  have hv : (⟨z i, v⟩ : Σ s : Tags Q, Bits Q s) = cubes Q a := by
    exact Sigma.ext hi (cast_heq _ _)
  refine ⟨⟨i, localCode Q (z i) v⟩, ?_⟩
  change (cubes Q).symm ⟨z i, (localCode Q (z i)).symm (localCode Q (z i) v)⟩ = a
  rw [Equiv.symm_apply_apply, hv, Equiv.symm_apply_apply]

theorem lookup_action (x : Address I → ZMod b) :
    wires (lookup Q z) (fun o => onCube Q (z o.1)
      (fun v => x (SparseCount.decode Q (z o.1) v)) ((localCode Q (z o.1)).symm o.2)) =
      globalAction Q z x := by
  classical
  funext a
  by_cases h : ∃ o, dest Q z o = a
  · calc
      _ = onCube Q (z (Classical.choose h).1)
          (fun v => x (SparseCount.decode Q (z (Classical.choose h).1) v))
          ((localCode Q (z (Classical.choose h).1)).symm (Classical.choose h).2) := by
            simp [wires, lookup, h]
      _ = globalAction Q z x (dest Q z (Classical.choose h)) :=
        (globalAction_dest Q z x (Classical.choose h)).symm
      _ = _ := congrArg (globalAction Q z x) (Classical.choose_spec h)
  · have hn : (cubes Q a).1 ∉ Set.range z := fun hr => h (dest_covers Q z hr)
    simp [wires, lookup, h, globalAction, hn, read]

def globalTable : DAG (ZMod b) (Address I) (Address I) :=
  (stackTable Q z T).seq (DAG.wire (lookup Q z))

theorem globalTable_count : (globalTable Q z T).count = ∑ i, (T (dim Q (z i))).count := by
  change (stackTable Q z T).count + 0 = _
  rw [Nat.add_zero,stackTable_count]

theorem globalTable_good (h : ∀ k, (T k).Good (shearPower k)) :
    (globalTable Q z T).Good (globalAction Q z) := by
  apply ((stackTable_good Q z T h).seq (DAG.wire_good (lookup Q z))).congr
  intro x a
  exact congrFun (lookup_action Q z x) a

def globalReverse [∀ i, Fintype (I i)] : Net (ZMod b) (Address I) (Address I) :=
  (globalTable Q z T).toNet.transpose

theorem globalReverse_size [∀ i, Fintype (I i)] : (globalReverse Q z T).size =
    2*(∑ i, (T (dim Q (z i))).count) + Fintype.card (Address I) := by
  rw [globalReverse,Net.transpose_size,DAG.size_toNet,globalTable_count]

theorem globalReverse_pair [∀ i, Fintype (I i)]
    (h : ∀ k, (T k).Good (shearPower k)) (x y : Address I → ZMod b) :
    BSV2.pairing (globalAction Q z x) y = BSV2.pairing x ((globalReverse Q z T).run y) := by
  classical
  rw [globalReverse,← Net.transpose_pair,(globalTable_good Q z T h).run]

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
