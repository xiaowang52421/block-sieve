import BSV2.MachineTransfer
import BSV2.RAMArgs
import BSV2.LunaMovesFiniteResult

/-! The listed inputs occupy the initial register prefix. Every other register is arbitrary, and every legal input vector fits the finite register file. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {R : ℕ} {xs : List ℕ}

def Loaded (xs : List ℕ) (w : Data M R) :=
  xs.length ≤ R ∧ ∀ i : Fin R, ∀ hi : i.val < xs.length, (w.regs i).val = xs[i.val]

theorem load_exists (m : WMem M) (hM : 0 < M)
    (hr : xs.length ≤ R) (hx : ∀ x ∈ xs, x < M) :
    ∃ v : Data M R, v.mem = m ∧ Loaded xs v := by
  let f : Fin R → Fin M := fun i => if h : i.val < xs.length then
    ⟨xs[i.val],hx _ (List.getElem_mem h)⟩ else ⟨0,hM⟩
  refine ⟨⟨m,f⟩,rfl,hr,fun i hi => ?_⟩
  change (f i).val = _
  simp only [f,dite_eq_left hi]

theorem frame_read (s : Mem) (xs : List ℕ) (i : ℕ) (hi : i < xs.length) :
    frame s xs i = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hi)

theorem Loaded.models {w : Data M R} (h : Loaded xs w) :
    ∃ s, Models ⟨liftMem w.mem,frame s xs⟩ w := by
  let a : Mem := fun j => if hj : j+xs.length<R then (w.regs ⟨j+xs.length,hj⟩).val else 0
  refine ⟨a,fun i => liftMem_at _ i,?_⟩
  intro i
  change frame a xs i.val = (w.regs i).val
  by_cases hi : i.val < xs.length
  · exact (frame_read a xs i.val hi).trans (h.2 i hi).symm
  · let j := i.val-xs.length
    have hji : j + xs.length = i.val := Nat.sub_add_cancel (by omega)
    have hj : j + xs.length < R := hji ▸ i.isLt
    calc
      _ = frame a xs (j+xs.length) := congrArg (frame a xs) hji.symm
      _ = a j := frame_get .. 
      _ = (w.regs i).val := by
        simp only [a,dite_eq_left hj]
        exact congrArg (fun u => (w.regs u).val) (Fin.ext hji)

end BSV2.RAM.Machine
