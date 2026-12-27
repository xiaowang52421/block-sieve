import BSV2.RAMLongMask

/-! The full family of masks costs only a linear number of visits in
sqrt n, even though the dense last levels may read the entire input. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open Filter Supply

def maskCost (p : ℕ) [Fact p.Prime] (a : ℕ → ℕ) (n j : ℕ) :=
  Seed.period n p (parameter n) (resolution a n)+1+prefixLength n j

theorem maskTime_eq {a : ℕ → ℕ} {N : ℕ} (h : Allowed a N x) (j : ℕ) :
    x.maskTime j = maskCost p a x.n j := by
  rw [← h.1.1,maskCost,← h.1.2]
  rfl

theorem powers_bound (l : ℕ) : (∑ j ∈ range l, 2^(j+1)) ≤ 2^(l+1) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,pow_succ 2 (l+1)]
    omega

theorem prefix_sum {n : ℕ} (hn : 0<n) :
    (∑ j ∈ range (H n+3), prefixLength n j) ≤ 32*n.sqrt := by
  refine (sum_le_sum (fun j _ => min_le_right n.sqrt (2^(j+1)))).trans
    ((powers_bound _).trans ?_)
  have hh := H_pos n
  rw [show H n+3+1=5+(H n-1) by omega,pow_add]
  exact Nat.mul_le_mul_left _ (sqrt_lower hn)

theorem level_counts {n S L : ℕ} (h : Seed.Ready p n L S) :
    (H n+3)*(h.layout.N+2) ≤ 12*n.sqrt := by
  have hN := h.layout.periodPos
  have he := h.layout.rankPos
  have hH := H_pos n
  have hr : H n*h.layout.N ≤ n.sqrt := by
    have hl : H n ≤ padding n*h.layout.e :=
      ((Gen.limit_height n).trans (Gen.limit_small _)).trans (Nat.le_mul_of_pos_right _ he)
    exact (Nat.mul_le_mul_right _ hl).trans ((h.design 0).padOK.trans h.resolution.2.1)
  exact (Nat.mul_le_mul (by omega : H n+3 ≤ 4*H n)
    (by omega : h.layout.N+2 ≤ 3*h.layout.N)).trans
    ((show 4*H n*(3*h.layout.N)=12*(H n*h.layout.N) by ring).le.trans
      (Nat.mul_le_mul_left _ hr))

theorem mask_budget (p : ℕ) [Fact p.Prime] {a : ℕ → ℕ} (ha : ∀ᶠ n in atTop, 0<a n) :
    Budgeted a 0 (layerTime (maskCost p a)) := by
  apply Budgeted.linear a 44
  filter_upwards [ha,parameter_eventually,resolution_eventually,Seed.ready p,
    eventually_ge_atTop 1] with n hn ht hr hb hpos
  have h := hb _ _ ht (hr 1 (a n) hn hn)
  have e (j : ℕ) : maskCost p a n j+1=h.layout.N+2+prefixLength n j := by
    change h.layout.N+1+prefixLength n j+1=_
    omega
  simp only [layerTime,e]
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul]
  have := prefix_sum hpos
  have := level_counts h
  omega

end

end BSV2.RAM.Main.Job
