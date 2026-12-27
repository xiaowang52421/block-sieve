import BSV2.LunaSectionQuote

/-! The rounded price satisfies the uniform profile contract. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Filter
noncomputable section
variable {p d : ℕ} [Fact p.Prime] {a : ℕ → ℕ} {k : ℕ}

theorem profiled_quoted : Profiled p d a k (quoted p d a k) := by
  classical
  unfold Profiled
  filter_upwards [quote_height_le_goal p d a k] with n hn
  intro h j hj
  let g := Cost.goal (h.design d) k (alpha a n) j
  have hH : (0:ℝ) < H n := by exact_mod_cast Cost.H_pos n
  have hg : (H n : ℝ) ≤ g := hn h j
  have hq : 1 ≤ ⌊g/(H n:ℝ)⌋₊ := Nat.le_floor
    ((le_div_iff₀ hH).2 (by simpa only [Nat.cast_one,one_mul] using hg))
  have hg' : 0 ≤ g/(H n:ℝ) := div_nonneg (hH.le.trans hg) hH.le
  change (((quoted p d a k n j+1:ℕ):ℝ)*H n) ≤ g
  rw [quoted,dite_eq_left h]
  change (((⌊g/(H n:ℝ)⌋₊ - 1 + 1:ℕ):ℝ)*H n) ≤ g
  rw [Nat.sub_add_cancel hq]
  exact (le_div_iff₀ hH).1 (Nat.floor_le hg')

end
end BSV2.RAM.Main.Job

