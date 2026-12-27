import BSV2.LunaSectionQuote
import BSV2.RAMMainStages

/-! An actual job's layer bound is covered by the uniform quoted price. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost
noncomputable section
variable {p d b k j R N : ℕ} [Fact p.Prime] {a : ℕ → ℕ}

theorem le_quoted (x : Job p d b) (hx : Allowed a N x)
    (h : ((R+1:ℕ):ℝ)*H x.n ≤ Cost.goal x.design k (alpha a x.n) j) :
    R ≤ quoted p d a k x.n j := by
  classical
  have ha : x.a = a := hx.1.1
  subst a
  have hH : (0:ℝ) < H x.n := by exact_mod_cast Cost.H_pos x.n
  have hq : R+1 ≤ ⌊Cost.goal x.design k (alpha x.a x.n) j / (H x.n:ℝ)⌋₊ :=
    Nat.le_floor ((le_div_iff₀ hH).2 h)
  unfold quoted
  rw [← hx.1.2,dite_eq_left x.ok]
  change R ≤ ⌊Cost.goal x.design k (alpha x.a x.n) j / (H x.n:ℝ)⌋₊ - 1
  omega

end
end BSV2.RAM.Main.Job
