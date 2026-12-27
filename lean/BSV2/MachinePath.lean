import BSV2.MachineWord

/-! A checked path has a finite execution of exactly the same length. Only the finite locations touched by the instruction set have to agree in the initial state. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

variable {R : ℕ}

def Simulates (M R : ℕ) := ∀ {a : Instr} {s : Cfg} {i j : ℕ} {w : Data M R} {u : Trace Cfg},
  a.slots ≤ R → Models s w → a.step i s = (j,u) → u.peak < M → u.valid = true →
  ∃ v, a.act i w = some (j,v) ∧ Models u.out v

theorem next_eq {w w' : Data M R} {a : Instr}
    (hf : P[i]? = some a) (ha : a.act i w = some (j,w'))
    (hi : i ≤ P.length) (hj : j ≤ P.length) :
    next P (⟨i,Nat.lt_succ_of_le hi⟩,w) = some (⟨j,Nat.lt_succ_of_le hj⟩,w') := by
  simp [next,hf,ha,hj]

theorem Path.finite (h : Path P M t i s j u) (he : Simulates M R) (hr : slots P ≤ R)
    {w : Data M R} (hs : Models s w) (hj : j ≤ P.length) :
    ∃ v, run P t (⟨i,Nat.lt_succ_of_le (h.pc_le hj)⟩,w) =
      some (⟨j,Nat.lt_succ_of_le hj⟩,v) ∧ Models u v := by
  induction h generalizing w with
  | nil => exact ⟨w,rfl,hs⟩
  | cons hf ha hp hv tail ih =>
    obtain ⟨w',hw',hh⟩ := he ((slots_le hf).trans hr) hs ha hp hv
    obtain ⟨v,hrun,hm⟩ := ih hh hj
    have hi := (List.getElem?_eq_some_iff.mp hf).choose.le
    refine ⟨v,?_,hm⟩
    rw [run,next_eq hf hw' hi (tail.pc_le hj)]
    exact hrun

theorem Path.halts (h : Path P M t 0 s P.length u) (he : Simulates M R)
    (hr : slots P ≤ R) {w : Data M R} (hs : Models s w) :
    ∃ v, Halts P t w v ∧ Models u v := by
  obtain ⟨v,hv,hm⟩ := h.finite he hr hs le_rfl
  exact ⟨v,⟨t,le_rfl,hv⟩,hm⟩

end BSV2.RAM.Machine
