import BSV2.AppendixUniformSearch

/-! Charge an explicit exponential stage counter to the actual verifier.
The additional branch has identical outcomes, and records its test in the
verifier's peak. The search and the generated machine still use this verifier. -/
namespace BSV2.Appendix.Gen.Verifier
open RAM
variable {R : Type} [CommRing R] {A : Engine R}

private theorem branch_same (a c : Calc) (s : Mem) :
    (Calc.branch a c c).value s = c.value s := by
  simp [Calc.value, Calc.eval, Stamp.after]

def slow (C : Verifier A) : Verifier A where
  body := .branch (Calc.triplePow (.var 1)) C.body C.body
  checks := by
    intro j z
    rw [branch_same]
    exact C.checks j z

private theorem body_peak_le (C : Verifier A) (j z : ℕ) :
    (C.body.eval (arguments j z)).peak ≤ C.peak j z := by
  have hf : (Calc.feeCode.eval (arguments j z)).out ≠ 0 := by
    change Calc.feeCode.value (arguments j z) ≠ 0
    rw [Calc.feeCode_value]
    exact Nat.ne_zero_of_lt (code_lt_fee z)
  simp only [peak, trial, Calc.eval, Stamp.after, hf, ↓reduceIte]
  exact le_max_right _ _

theorem slow_peak (C : Verifier A) (j z : ℕ) : 3^j ≤ (C.slow.peak j z) := by
  have h := Calc.out_le (arguments j z) (Calc.triplePow (.var 1))
  change (Calc.triplePow (.var 1)).value (arguments j z) ≤ _ at h
  rw [Calc.triplePow_value] at h
  change 3^j ≤ _ at h
  have h' : 3^j ≤ (C.slow.body.eval (arguments j z)).peak := by
    change 3^j ≤ max _ _
    exact h.trans (le_max_left _ _)
  exact h'.trans (body_peak_le C.slow j z)

theorem slow_audit (C : Verifier A) (j : ℕ) : 3^j ≤ C.slow.audit j :=
  (C.slow_peak j 0).trans
    (Finset.le_sup (f := C.slow.peak j) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

end BSV2.Appendix.Gen.Verifier
