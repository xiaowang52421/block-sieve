import BSV2.RAMLongRun

/-! Sum the layer ceilings for the chosen resolution. Each bound
includes the loop increment. The loss of nine powers of ell is uniform
in the denominator, even for a denominator varying with n. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open Filter

def alpha (a : ℕ → ℕ) (n : ℕ) : ℝ := 1/2+2*(1/(a n:ℝ))

def Profiled (p d : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (k : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ h : Seed.Ready p n (parameter n) (resolution a n),
    ∀ j ∈ Cost.loop (H n), ((T n j+1:ℕ):ℝ)*H n ≤ Cost.goal (h.design d) k (alpha a n) j

variable {a : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {k : ℕ}

theorem Profiled.bound (h : Profiled p d a k T) (ha : ∀ᶠ n in atTop, 0<a n) :
    Budgeted a (k+9) (layerTime T) := by
  refine ⟨45*1600*(k+1),?_⟩
  filter_upwards [ha,h,parameter_eventually,resolution_eventually,Seed.ready p,
    variable_resolution k 0] with n hp' hn ht hr hD hc
  have hs : Resolution n (resolution a n) := hr 1 (a n) hp' hp'
  have g := hD _ _ ht hs
  let r : Counts := ⟨0,0,0,fun j => T n j+1,0,0,0⟩
  have hf : Fits (g.design d) (alpha a n) k 0 r :=
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,hn g,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  have e : (1:ℝ)/2 ≤ alpha a n := le_add_of_nonneg_right (by positivity)
  have hu := hc _ _ _ _ _ _ _ e hs ht hf
  have he := amount_bound hp' (show 1≤a n from hp') hs
    (show (1:ℝ)/a n = ((1:ℕ):ℝ)/a n by simp)
  have hu' := hu.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have e' : r.total n = layerTime T n := by
    simp only [Counts.total,r,layerTime,Cost.loop,zero_add,add_zero]
  rw [e',Cost.factor_eq] at hu'
  refine hu'.trans_eq ?_
  unfold rateScale
  push_cast
  ring

end

end BSV2.RAM.Main.Job
