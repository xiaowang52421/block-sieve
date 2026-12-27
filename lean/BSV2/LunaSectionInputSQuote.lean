import BSV2.ResolutionContracts
import BSV2.LunaRateInputSLayers
import BSV2.LunaSectionQuoteProfile

/-! Round a design's real price at a supplied resolution. -/
namespace BSV2.RAM.AtResolution
open Wave Boundary Cost Supply
noncomputable section

def quoted (p d : ℕ) [Fact p.Prime] (β : ℕ → ℝ) (k n S j : ℕ) : ℕ := by
  classical
  exact if h : Seed.Ready p n (parameter n) S then
    ⌊Cost.goal (h.design d) k (β n) j / (H n : ℝ)⌋₊ - 1
  else 0

theorem le_quoted {p d n S k j R : ℕ} [Fact p.Prime] (β : ℕ → ℝ)
    (h : Seed.Ready p n (parameter n) S)
    (hr : ((R+1 : ℕ) : ℝ)*(H n : ℝ) ≤ Cost.goal (h.design d) k (β n) j) :
    R ≤ quoted p d β k n S j := by
  classical
  have hh : (0:ℝ) < H n := by exact_mod_cast Cost.H_pos n
  have hf : R+1 ≤ ⌊Cost.goal (h.design d) k (β n) j / (H n : ℝ)⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hh).2 hr)
  rw [quoted,dite_eq_left h]
  omega

theorem quoted_le_goal {p d n S k j : ℕ} [Fact p.Prime] (β : ℕ → ℝ)
    (h : Seed.Ready p n (parameter n) S) (hb : 0 ≤ β n)
    (hn : H n * H n ≤ n.sqrt) :
    (((quoted p d β k n S j+1 : ℕ) : ℝ)*(H n : ℝ)) ≤ Cost.goal (h.design d) k (β n) j := by
  classical
  have hS : H n ≤ S := Nat.le_of_mul_le_mul_left (hn.trans h.resolution.2.2) (Cost.H_pos n)
  have hg : (H n : ℝ) ≤ Cost.goal (h.design d) k (β n) j :=
    (show (H n : ℝ) ≤ S by exact_mod_cast hS).trans
      (Main.Job.quote_goal_ge_resolution h k j hb)
  have hh : (0:ℝ) < H n := by exact_mod_cast Cost.H_pos n
  let g := Cost.goal (h.design d) k (β n) j
  have hq : 1 ≤ ⌊g/(H n:ℝ)⌋₊ := Nat.le_floor
    ((le_div_iff₀ hh).2 (by simpa only [Nat.cast_one,one_mul] using hg))
  have hp : 0 ≤ g/(H n:ℝ) := div_nonneg (hh.le.trans hg) hh.le
  change (((quoted p d β k n S j+1:ℕ):ℝ)*(H n:ℝ)) ≤ g
  rw [quoted,dite_eq_left h]
  change (((⌊g/(H n:ℝ)⌋₊-1+1:ℕ):ℝ)*(H n:ℝ)) ≤ g
  rw [Nat.sub_add_cancel hq]
  exact (le_div_iff₀ hh).1 (Nat.floor_le hp)

end
end BSV2.RAM.AtResolution