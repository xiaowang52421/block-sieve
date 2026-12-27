import BSV2.RAMLongProfile

/-! A uniform layer price obtained by rounding down the design budget. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Filter
noncomputable section
variable {p d : ℕ} [Fact p.Prime]

def quoted (p d : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (k n j : ℕ) : ℕ := by
  classical
  exact
  if h : Seed.Ready p n (parameter n) (resolution a n) then
    ⌊Cost.goal (h.design d) k (alpha a n) j / (H n : ℝ)⌋₊ - 1
  else 0

theorem quote_goal_ge_resolution {n L S : ℕ} (h : Seed.Ready p n L S)
    (k j : ℕ) {α : ℝ} (ha : 0 ≤ α) : (S : ℝ) ≤ Cost.goal (h.design d) k α j := by
  let D := h.design d
  have hd : deficit D.layout.N j < H n := by
    have hh := Nat.log_lt_of_lt_pow D.layout.periodPos.ne' (Cost.period_cap D h.resolution)
    unfold deficit
    omega
  have hprof : 1 ≤ Cost.profile (H n) α (deficit D.layout.N j) := by
    unfold Cost.profile
    refine le_min (Real.one_le_rpow (by exact_mod_cast Cost.H_pos n) ha) ?_
    apply Real.one_le_rpow
    · apply (le_div_iff₀ (by positivity)).2
      have he : 1 + deficit D.layout.N j ≤ H n := by omega
      simpa only [one_mul] using
        (show (1:ℝ) + (deficit D.layout.N j : ℝ) ≤ H n by exact_mod_cast he)
    · positivity
  have hnum : 32*S ≤ load n k * D.layout.e * D.layout.r * D.layout.N := by
    have he := h.length.2.2.2.2.1
    change 32*S ≤ D.layout.e * D.layout.r * D.layout.N at he
    refine he.trans ?_
    simpa only [Nat.mul_assoc] using
      (Nat.le_mul_of_pos_left (D.layout.e * D.layout.r * D.layout.N) (Cost.load_pos n k))
  have hnum' : (32:ℝ)*S ≤ (load n k : ℝ)*D.layout.e*D.layout.r*D.layout.N := by
    exact_mod_cast hnum
  change (S : ℝ) ≤ Cost.goal D k α j
  unfold Cost.goal
  have hS : (S : ℝ) ≤ (32:ℝ)*S := by exact_mod_cast (show S ≤ 32*S by omega)
  exact (hS.trans hnum').trans (le_mul_of_one_le_right (by positivity) hprof)

theorem quote_height_le_goal (p d : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : Seed.Ready p n (parameter n) (resolution a n), ∀ j,
      (H n : ℝ) ≤ Cost.goal (h.design d) k (alpha a n) j := by
  filter_upwards [Cost.H_absorb_nat 1 2] with n hn
  intro h j
  have hH : H n ≤ resolution a n := by
    have hh : H n * H n ≤ n.sqrt := by simpa only [one_mul,pow_two] using hn
    exact Nat.le_of_mul_le_mul_left (hh.trans h.resolution.2.2) (Cost.H_pos n)
  have ha : 0 ≤ alpha a n := by unfold alpha; positivity
  exact (by exact_mod_cast hH : (H n : ℝ) ≤ resolution a n) |>.trans
    (quote_goal_ge_resolution (d:=d) h k j ha)

end
end BSV2.RAM.Main.Job

