import BSV2.LunaEdgesInputSFiniteOn

/-! The finite register file may be completed arbitrarily beyond the two input words. -/
namespace BSV2.RAM.AtResolution
open FiniteWords Cost
variable {b K n S : ℕ} {q : Cmd} {T : ℕ → ℕ → ℕ} {R : ℕ → ℕ → Prop}

def tailRegs (v : WordRegisters n K q) : WordRegisters n K q := fun i =>
  if h : i.val+2 < q.regCount then v ⟨i.val+2,h⟩ else 0

theorem inputRegs_tail (v : WordRegisters n K q) (hn : n < wordSize n K)
    (hs : S < wordSize n K)
    (hv0 : ∀ h : 0 < q.regCount, (v ⟨0,h⟩).val = n)
    (hv1 : ∀ h : 1 < q.regCount, (v ⟨1,h⟩).val = S) :
    projectRegs q (frame (liftRegs (tailRegs v)) [n,S]) = v := by
  funext i
  apply Fin.ext
  change frame (liftRegs (tailRegs v)) [n,S] i.val % wordSize n K = (v i).val
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => simpa only [frame,push,Nat.mod_eq_of_lt hn] using (hv0 hi).symm
  | succ i =>
    cases i with
    | zero => simpa only [frame,push,Nat.mod_eq_of_lt hs] using (hv1 hi).symm
    | succ i =>
      have h₁ : i < q.regCount := by omega
      have h₂ : i+2 < q.regCount := by omega
      have h₃ : (v ⟨i+2,h₂⟩).val < wordSize n K := (v _).isLt
      simp only [frame,push,liftRegs,h₁,dite_true,tailRegs,h₂,Nat.mod_eq_of_lt h₃]

def WordResultRegs (T : ℕ → ℕ → ℕ) (q : Cmd) (n S K : ℕ) (F G : ℕ → ZMod b)
    (w : WordMemory n K) (v : WordRegisters n K q) (tr : Trace (WordMemory n K)) : Prop :=
  runWord q w v = some tr ∧ tr.ticks ≤ T n S ∧ tr.peak < wordSize n K ∧ tr.valid = true ∧
    Holds n 2 (tableConvolution n F G) (liftMem tr.out)

theorem FiniteOn.run_regs (h : FiniteOn R b K T q) (hR : ∀ n S, R n S → S ≤ n.sqrt)
    (hs : R n S) (F G : ℕ → ZMod b) (w : WordMemory n K) (v : WordRegisters n K q)
    (hi : Inputs n F G (liftMem w))
    (hv0 : ∀ h : 0 < q.regCount, (v ⟨0,h⟩).val = n)
    (hv1 : ∀ h : 1 < q.regCount, (v ⟨1,h⟩).val = S) :
    ∃ tr, WordResultRegs T q n S K F G w v tr := by
  have hn := input_lt_word n K h.1
  have hS := ((hR n S hs).trans (Nat.sqrt_le_self n)).trans_lt hn
  obtain ⟨tr,htr⟩ := h.2.2.2.1 n S hs F G w (tailRegs v) hi
  refine ⟨tr,?_,htr.2⟩
  rw [← inputRegs_tail v hn hS hv0 hv1]
  exact htr.1

end BSV2.RAM.AtResolution
