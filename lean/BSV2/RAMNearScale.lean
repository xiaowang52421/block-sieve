import BSV2.RAMDenseBound

/-! One time function has to satisfy every positive slack above one quarter.
The program and the balance denominator are fixed before the slack is chosen. -/
namespace BSV2.RAM.Main.Near
open Cost Filter Asymptotics Job
open Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Recovery (block context)
variable {b p d n k : ℕ} {t u : ℕ → ℕ}
noncomputable section

def horizon (δ : ℝ) (n : ℕ) := Cost.target (1/4+δ) n
def Fits (t : ℕ → ℕ) := ∀ δ : ℝ, 0<δ → ∃ C : ℕ, ∀ᶠ n in atTop, (t n:ℝ) ≤ C*horizon δ n

theorem Fits.mono (q : Fits t) (v : ∀ᶠ n in atTop, u n≤t n) : Fits u := by
  intro δ hδ
  obtain ⟨C,hC⟩ := q δ hδ
  exact ⟨C,(v.and hC).mono fun _ h => (Nat.cast_le.mpr h.1).trans h.2⟩

theorem Fits.add (q : Fits t) (v : Fits u) : Fits (fun n => t n+u n) := by
  intro δ hδ
  obtain ⟨C,hC⟩ := q δ hδ
  obtain ⟨D,hD⟩ := v δ hδ
  refine ⟨C+D,?_⟩
  filter_upwards [hC,hD] with n hc hd
  rw [Nat.cast_add,Nat.cast_add,add_mul]
  exact add_le_add hc hd

theorem Fits.scale (q : Fits t) (i : ℕ) : Fits (fun n => i*t n) := by
  intro δ hδ
  obtain ⟨C,hC⟩ := q δ hδ
  refine ⟨i*C,?_⟩
  filter_upwards [hC] with n hc
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem Fits.strict (q : Fits t) {ε : ℝ} (he : 0<ε) :
    (fun n => (t n:ℝ)) =o[atTop] goalRate (1/4+ε) := by
  obtain ⟨C,hC⟩ := q (ε/2) (half_pos he)
  have e : (fun n => (t n:ℝ)) =O[atTop] Cost.target (1/4+ε/2) := by
    apply IsBigO.of_bound (C:ℝ)
    filter_upwards [hC] with n hn
    unfold Cost.target
    rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact hn
  exact (e.trans_isLittleO (gap_little (show 1/4+ε/2<1/4+ε by linarith))).trans_isBigO
    (rate_compare (by positivity))

end

end BSV2.RAM.Main.Near
