import BSV2.UnitStepWidth

/-! Decompose an actual arithmetic fetch into its two finite operands, the result write and the path length. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

variable {i j d k : ℕ} {o : Op} {w : WordState P bits R} {v : Data (2^bits) R}

theorem operands (h : meteredAct w.1.val w.2 (.op d o i j) = some ((k,v),c)) :
    ∃ x y, w.2.read i = some x ∧ w.2.read j = some y ∧ o.legal y.val = true ∧
      w.2.set d (wordOp o (BitVec.ofFin x) (BitVec.ofFin y)).toNat = some v ∧
      k = w.1.val+1 ∧ c = (macroCode o).cost (BitVec.ofFin x) (BitVec.ofFin y) := by
  simp only [meteredAct,macroCode_eval] at h
  cases hx : w.2.read i with
  | none => simp [hx] at h
  | some x =>
    cases hy : w.2.read j with
    | none => simp [hx,hy] at h
    | some y =>
      simp only [hx,hy,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      next hl =>
        cases hs : w.2.set d (wordOp o (BitVec.ofFin x) (BitVec.ofFin y)).toNat with
        | none => simp [hs] at h
        | some z =>
          simp only [hs,Option.bind_some,pure,Option.some.injEq,Prod.mk.injEq] at h
          obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
          exact ⟨x,y,rfl,rfl,hl,hs,rfl,rfl⟩
      next => contradiction

end BSV2.RAM.Machine.UnitStep
