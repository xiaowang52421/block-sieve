import BSV2.RAMLongProfile

/-! An independent setup for each level is affordable. The first term
covers global work, the second term covers a pass per physical address. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
open Filter Supply
variable {n L S : ℕ}

def prepTime (n N g : ℕ) := padding n^g+N*limit n^g

theorem setup_per_layer (p d g : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ L S (h : Seed.Ready p n L S),
      prepTime n (h.design d).layout.N g * H n ≤ 2*S := by
  filter_upwards [Gen.limit_absorb (g+1),short_absorb (g+2) 8] with n ha hb
  intro L S h
  let D := h.design d
  have e : padding n^(g+2) ≤ n.sqrt := by
    unfold padding
    rwa [← pow_mul,Nat.mul_comm _ (g+2)]
  have hh := (Gen.limit_height n).trans (Gen.limit_small n)
  have hl : padding n^g*H n ≤ S := by
    apply Nat.le_of_mul_le_mul_left _ (H_pos n)
    refine le_trans ?_ (e.trans h.resolution.2.2)
    rw [show padding n^(g+2) = padding n*(padding n^g*padding n) by
      rw [pow_add,pow_two]; ring]
    exact Nat.mul_le_mul hh (Nat.mul_le_mul_left _ hh)
  have hr : D.layout.N*limit n^g*H n ≤ S := by
    rw [Nat.mul_assoc,Nat.mul_comm D.layout.N]
    refine (Nat.mul_le_mul_right _ ?_).trans D.padOK
    exact (Nat.mul_le_mul_left _ (Gen.limit_height n)).trans
      ((show limit n^g*limit n ≤ padding n by rwa [pow_succ] at ha).trans
        (Nat.le_mul_of_pos_right _ D.layout.rankPos))
  rw [prepTime,add_mul,two_mul]
  exact Nat.add_le_add hl hr

theorem goal_base (h : Seed.Ready p n L S) {α : ℝ} (ha : 0 ≤ α) (ha' : α≤1)
    (k j d : ℕ) : 8*(S:ℝ) ≤ Cost.goal (h.design d) k α j := by
  let D := h.design d
  have h₁ : 32*(S:ℝ) ≤ (load n k:ℝ)*D.layout.e*D.layout.r*D.layout.N := by
    exact_mod_cast D.lengthLo.trans ((Nat.le_mul_of_pos_left _ (load_pos n k)).trans_eq
      (by simp only [Nat.mul_assoc]))
  have h₂ := SparseCount.profile_unit ha ha' (H_pos n) (log_cap D h.resolution j)
  have h₃ := mul_le_mul_of_nonneg_right h₁
    (SparseCount.profile_nonneg (H n) (deficit D.layout.N j) α)
  unfold Cost.goal
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) S)]

end

end BSV2.RAM.Main.Job
