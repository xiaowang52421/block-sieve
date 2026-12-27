import BSV2.RAMScale
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt

namespace BSV2

theorem real_heights {n : ℕ} (hn : 0 < n) :
    H n = ⌈Real.logb 2 ((n.sqrt : ℝ) + 1)⌉₊ ∧
      ell n = 1 + ⌈Real.logb 2 (H n : ℝ)⌉₊ := by
  constructor
  · rw [← RAM.height_clog hn]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      (Real.natCeil_logb_natCast 2 (n.sqrt + 1)).symm
  · rw [ell, ← Real.natCeil_logb_natCast 2 (H n)]
    simp only [Nat.cast_ofNat]
    omega

theorem nat_sqrt_eq_real_floor (n : ℕ) : n.sqrt = ⌊Real.sqrt (n : ℝ)⌋₊ :=
  Real.nat_floor_real_sqrt_eq_nat_sqrt.symm

end BSV2
