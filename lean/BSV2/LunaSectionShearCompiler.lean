import BSV2.ShearSource
import BSV2.AppendixBank

/-! A fixed compiler turns each accepted stage into a uniform shear source. -/
namespace BSV2.Appendix.Gen.Emit.Bank
open RAM Tensor Cost
variable {b j : ℕ} [NeZero b] {α : ℝ}

def ofCompiler (A : Engine (ZMod b)) (C : Compiler A)
    (hj : 3 ≤ j) (ha : Cost.stageRate j ≤ α) : UniformShear b α where
  factor := fee (A.code j)
  tag := A.code j
  degree := max C.degree 7
  body := C.body
  table := A.selected j
  small := (code_lt_fee _).le
  good := fun k => (A.selected_correct hj le_rfl k).1
  count := by
    intro k
    have h := (A.selected_correct hj (le_refl (fee (A.code j))) k).2
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k+1 by omega)) ha)
      (by positivity))
  generate := by
    intro t k m s
    let J : BSV2.Appendix.Gen.Emit.Job A := ⟨t, fee (A.code j), k, j, hj, le_rfl⟩
    obtain ⟨w, hw, hk, hp⟩ := C.correct J m s
    have ht : J.scale * J.control^C.degree ≤ steps (fee (A.code j)) k (max C.degree 7) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (show 0 < J.control by change 0 < fee (A.code j)+k+2; omega) (le_max_left ..))
    have hb : J.words^C.degree ≤
        ((t+2)*(fee (A.code j)+k+2)*2^k)^(max C.degree 7) :=
      Nat.pow_le_pow_right (by positivity) (le_max_left ..)
    have hs : space (fee (A.code j)) k ≤ steps (fee (A.code j)) k (max C.degree 7) :=
      (space_le ..).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega) (le_max_right ..)))
    exact ⟨w, raisePeak (hw.mono ht) hb, hk.subset le_rfl (Nat.add_le_add_left hs _), hp⟩

end BSV2.Appendix.Gen.Emit.Bank