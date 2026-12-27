import BSV2.UnitStepMachine

/-! The answer address at size one already forces room for every short primitive block, including on the empty instance. -/
namespace BSV2.RAM.Machine.UnitStep
open BitCost FiniteWords
variable {P : List Instr} {bits K b n R a c t : ℕ} {xs : List ℕ}

theorem width_of_one (h : AnswerCost b K R P 1 xs) (n : ℕ) : 5 < 2^wordBits n K := by
  obtain ⟨_,v,_,_,_,_,ho⟩ := h.impulse
  have hq : 1 ∈ quotients 1 := small_mem (mem_initial.mpr ⟨by decide,by decide⟩)
  obtain ⟨h₁,_⟩ := ho 1 hq
  have he : cell 2 (key 1 1) = 5 := by decide
  rw [he] at h₁
  have hn : 1 ≤ Nat.log 2 (n+2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hl : Nat.log 2 (1+2) ≤ Nat.log 2 (n+2) := by
    rw [show Nat.log 2 (1+2) = 1 by decide]
    exact hn
  exact h₁.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right K (Nat.succ_le_succ hl)))

theorem width (h : RunsProblem b K R P) (n : ℕ) : 5 < 2^wordBits n K :=
  width_of_one (h.2 1).1 n

theorem macro_fits (o : Op) (hw : 5 < 2^bits) :
    (code bits o).size ≤ 5 ∧ (code bits o).size < 2^bits := by
  have h := Primitive.macro_array_size bits 0 o
  exact ⟨h,h.trans_lt hw⟩

end BSV2.RAM.Machine.UnitStep
