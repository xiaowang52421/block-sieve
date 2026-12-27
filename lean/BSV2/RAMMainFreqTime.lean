import BSV2.RAMMainLoop

/-! The instruction bound includes materializing all wide panels,
calling the kernels and visiting the padded final group. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes
open Recovery (block gap)
open Appendix.Product Appendix.Product.Machine
variable {p d b : ℕ} [hp : Fact p.Prime]
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
  {a u v : X → ℕ}


noncomputable section
open Filter

def freqRate (q : ℕ) := freqFactor q (5 + Freq.charge q * 24^32)

theorem cells_short (x : Job p d b) : x.cells ≤ shortLength x.design := by
  have h : x.cells = x.design.layout.e * (x.design.layout.r*(H x.n+3)) :=
    Nat.mul_comm .. 
  rw [h]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_left _ (by decide : 0<3)))).trans (short_radius x.design)

theorem group_time (x : Job p d b) :
    x.panelSize+x.kernelTime+1 ≤ (5+Freq.charge (p^(d+1))*24^32)*
      shortLength x.design*ell x.n^256 := by
  have h₁ := Nat.pow_le_pow_left (short_bits x.ok.smooth x.cells_short) 32
  rw [mul_pow,← pow_mul] at h₁
  have h₂ : x.cells ≤ x.cells * ell x.n^256 :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (ell_pos _))
  have h₃ : x.kernelTime ≤ Freq.charge (p^(d+1))*x.cells*(24^32*ell x.n^256) :=
    Nat.mul_le_mul_left _ h₁
  have h₄ : x.panelSize+1 ≤ 5*(x.cells*ell x.n^256) := by
    rw [x.panel_eq]
    have := x.cells_pos
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ x.cells_short))
  exact (show x.panelSize+x.kernelTime+1=x.panelSize+1+x.kernelTime by omega).le.trans
    ((Nat.add_le_add h₄ h₃).trans_eq (by ring))

theorem freq_limit (x : Job p d b) (hn : H x.n ≤ x.P.N) :
    x.freqTime ≤ freqRate (p^(d+1))*ell x.n^256*x.S :=
  all_frequencies (two ..) hn x.group_time

theorem enough (p d b : ℕ) [Fact p.Prime] :
    ∀ᶠ n : ℕ in atTop, ∀ x : Job p d b, x.n=n → H x.n ≤ x.P.N := by
  filter_upwards [enough_frequencies 1] with n hn
  rintro x rfl
  exact long_enough x.design x.ok.smooth x.ok.resolution hn

end

end BSV2.RAM.Main.Job
