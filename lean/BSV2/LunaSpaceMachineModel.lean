import BSV2.MachineWord

/-! Finite words agree with the source configuration under primitive updates. -/
namespace BSV2.RAM.Machine
open Lower
variable {M R : ℕ} {s : Cfg} {w : Data M R} {d x : ℕ}

theorem Models.read (h : Models s w) (hd : d<R) :
    w.read d = some (w.regs ⟨d,hd⟩) ∧ (w.regs ⟨d,hd⟩).val = s.regs d :=
  ⟨by simp [Data.read,hd],(h.2 ⟨d,hd⟩).symm⟩

theorem Models.set (h : Models s w) (hd : d<R) (hx : x<M) :
    ∃ v, w.set d x = some v ∧ Models (s.set d x) v := by
  let v : Data M R := {w with regs := Function.update w.regs ⟨d,hd⟩ ⟨x,hx⟩}
  refine ⟨v,by simp [Data.set,hd,hx,v],h.1,?_⟩
  intro i
  change write s.regs d x i.val = (Function.update w.regs ⟨d,hd⟩ ⟨x,hx⟩ i).val
  by_cases hi : i.val=d
  · have hi' : i = ⟨d,hd⟩ := Fin.ext hi
    subst i
    simp [write]
  · have hi' : i ≠ (⟨d,hd⟩ : Fin R) := fun he => hi (congrArg Fin.val he)
    simpa [write,hi,Function.update_of_ne hi'] using h.2 i

theorem Models.put (h : Models s w) (a x : Fin M) :
    Models (s.put a.val x.val) (w.put a x) := by
  constructor
  · intro i
    change write s.mem a.val x.val i.val = (Function.update w.mem a x i).val
    by_cases hi : i=a
    · subst i
      simp [write]
    · have hi' : i.val ≠ a.val := fun he => hi (Fin.ext he)
      simpa [write,hi',Function.update_of_ne hi] using h.1 i
  · exact h.2

end BSV2.RAM.Machine
