import BSV2.RAMLongSetup

/-! Separate the two generation charges from the packed replay bound.
They fit with room for the outer increment even at the sparsest level. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open Filter
variable {a : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {k g : ℕ}

theorem alpha_bounds {n : ℕ} (h : 4 ≤ a n) : (1:ℝ)/2 ≤ alpha a n ∧ alpha a n ≤ 1 := by
  have h₁ : (4:ℝ) ≤ a n := by exact_mod_cast h
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) h₁
  unfold alpha
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith

theorem charge_prep (ha : ∀ᶠ n in atTop, 4≤a n)
    (h : ∀ᶠ n in atTop, ∀ r : Seed.Ready p n (parameter n) (resolution a n),
      ∀ j ∈ Cost.loop (H n), ∃ u : ℕ, T n j ≤ prepTime n r.layout.N g+u ∧
        (u:ℝ)*H n ≤ Cost.goal (r.design d) k (alpha a n) j) :
    Profiled p d a (80*(k+1)) T := by
  filter_upwards [ha,h,setup_per_layer p d g] with n hn hv hp'
  intro r j hj
  obtain ⟨u,hu,hw⟩ := hv r j hj
  have e : prepTime n r.layout.N g*H n ≤ 2*resolution a n := hp' _ _ r
  have hl := (alpha_bounds hn).2
  have he := goal_base r ((by norm_num : (0:ℝ)≤1/2).trans (alpha_bounds hn).1) hl k j d
  have ht : H n ≤ prepTime n r.layout.N g*H n :=
    Nat.le_mul_of_pos_left _ (Nat.add_pos_left (Nat.pow_pos (by unfold Supply.padding; positivity)) _)
  have hr : (T n j+1)*H n ≤ 4*resolution a n+u*H n := by
    have h' := Nat.mul_le_mul_right (H n) hu
    rw [add_mul] at h'
    rw [add_mul,one_mul]
    omega
  have hz : ((T n j+1:ℕ):ℝ)*H n ≤ 4*(resolution a n:ℝ)+u*(H n:ℝ) := by exact_mod_cast hr
  refine le_trans ?_ (scale_goal _ _ _ (by omega : k ≤ 80*(k+1)) (Nat.le_succ _))
  linarith only [hz,he,hw,Nat.cast_nonneg (α:=ℝ) (resolution a n)]

end

end BSV2.RAM.Main.Job
