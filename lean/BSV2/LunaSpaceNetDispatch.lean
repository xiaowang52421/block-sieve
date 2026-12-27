import BSV2.ListedShearDecode
import BSV2.LunaMovesNetStack

/-! The ledger dispatch as an explicit stack of the pages read from memory. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount BSV2.Appendix.Gen
open BSV2.Appendix.Gen.Emit.Bank
noncomputable section

private theorem find_mem {A : Type} (l : List A) (p : A → Bool) {a : A}
    (h : l.find? p = some a) : a ∈ l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : p b = true
    · have he : b=a := by simpa [List.find?,hb] using h
      simp [← he]
    · have hh : l.find? p = some a := by simpa [List.find?,hb] using h
      exact List.mem_cons_of_mem _ (ih hh)

theorem blockAt_lt {N j : ℕ} {m : Mem} {o r : ℕ} (h : blockAt N m o r = some j) :
    j < m (o+2) := by
  unfold blockAt at h
  exact List.mem_range.mp (find_mem _ _ h)

def blockNet (b v K N V : ℕ) (m : Mem) (t o : ℕ) (j : Fin (m (o+2))) :
    Net (ZMod b) (Fin V) (Fin (2^(m (widthAt o N+j.val)))) :=
  let k := m (widthAt o N+j.val)
  let d := m (offsetAt o N+j.val)
  let a := address t v K k
  let P := unpack b m a (m (a+span v k)) k
  (P.toNet.pre (fun g => inputAt V m o (d+(RAM.Tape.cubeCode k g).val))).post
    (RAM.Tape.cubeCode k).symm

def outputAt (N V : ℕ) (m : Mem) (o : ℕ) (i : Fin V) :
    Option (Σ j : Fin (m (o+2)), Fin (2^(m (widthAt o N+j.val)))) :=
  let r := routeWord m o i.val
  (blockAt N m o r).bind fun j =>
    if hj : j < m (o+2) then
      if hr : r - m (offsetAt o N+j) < 2^(m (widthAt o N+j)) then
        some ⟨⟨j,hj⟩,⟨r-m (offsetAt o N+j),hr⟩⟩
      else none
    else none

def dispatchNet (b v K N V : ℕ) (m : Mem) (t o : ℕ) : Net (ZMod b) (Fin V) (Fin V) :=
  (Net.collectFin (blockNet b v K N V m t o)).seq (.finish (outputAt N V m o))

theorem blockNet_size (b v K N V : ℕ) (m : Mem) (t o : ℕ) (j : Fin (m (o+2))) :
    (blockNet b v K N V m t o j).size =
      (unpack b m (address t v K (m (widthAt o N+j.val)))
        (m (address t v K (m (widthAt o N+j.val)) + span v (m (widthAt o N+j.val))))
        (m (widthAt o N+j.val))).count := by
  simp only [blockNet,Net.size_post,Net.size_pre,DAG.size_toNet]

theorem size_dispatchNet (b v K N V : ℕ) (m : Mem) (t o : ℕ) :
    (dispatchNet b v K N V m t o).size =
      ∑ j : Fin (m (o+2)), (unpack b m (address t v K (m (widthAt o N+j.val)))
        (m (address t v K (m (widthAt o N+j.val)) + span v (m (widthAt o N+j.val))))
        (m (widthAt o N+j.val))).count := by
  simp only [dispatchNet,Net.size_seq,Net.size,Nat.add_zero,Net.size_collectFin,blockNet_size]

theorem dispatchNet_run (b v K N V : ℕ) (m : Mem) (t o : ℕ) :
    (dispatchNet b v K N V m t o).run = dispatch b v K N m t o := by
  funext x i
  simp only [dispatchNet,Net.run_seq,Net.run,wires]
  unfold outputAt dispatch
  dsimp only
  cases h : blockAt N m o (routeWord m o i.val) with
  | none => simp only [Option.bind_none,Option.elim_none,read]
  | some j =>
    have hj : j < m (o+2) := blockAt_lt h
    by_cases hr : routeWord m o i.val - m (offsetAt o N+j) < 2^(m (widthAt o N+j))
    · simp only [Option.bind_some,dite_eq_left hj,dite_eq_left hr,read_some,
        Net.run_collectFin,Option.elim_some,readBlock]
      rw [blockNet,Net.run_post,Net.run_pre]
      rfl
    · simp only [Option.bind_some,dite_eq_left hj,dite_eq_right hr,read,Option.elim_some,Option.elim_none,
        readBlock]

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
