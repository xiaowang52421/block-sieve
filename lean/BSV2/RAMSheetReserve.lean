import BSV2.RAMSheetBudget

/-! The existing scan majorant absorbs a complete coding pass including the logarithmic factors. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
open SparseCount (scanWork denseCap scan extDegree)

omit [Fact (1<p^(d+1))] in
theorem sample_size (z : WideJob p d b) (v : Request) :
    aux z v ≤ 4*ell z.val.n ∧ ShortCost.bits (2*samples z v) ≤ 4*ell z.val.n := by
  have hs : samples z v ≤ 2*H z.val.n := (Nat.div_le_self ..).trans (axes_le z)
  have ht := height_lt z.val.n
  have he := ell_pos z.val.n
  constructor
  · exact (Curve.rank_le ..).trans
      ((Nat.mul_le_mul_left 2 (SparseCount.extDegree_le hp.out.two_le ht hs)).trans (by omega))
  have h : 2*samples z v ≤ 2^(ell z.val.n+2) := by rw [pow_add]; omega
  have hm := Nat.log_mono_right (b:=2) h
  rw [Nat.log_pow (by decide)] at hm
  unfold ShortCost.bits
  omega

theorem floor_power {n U N l : ℕ} {α : ℝ} (ha : 0≤α) :
    N*U*(ell n)^35 ≤ denseCap U (ell n) 102 α N l := by
  apply Nat.le_floor
  simp only [Nat.cast_mul,Nat.cast_pow]
  have h : (ell n:ℝ)^35 ≤ (ell n:ℝ)^102 :=
    pow_le_pow_right₀ (by exact_mod_cast ell_pos n) (by decide)
  have hi : (1:ℝ) ≤ ((l:ℝ)+1)^α := Real.one_le_rpow (by simp) ha
  calc
    _ = (ell n:ℝ)^35 * U * N := by ring
    _ ≤ (ell n:ℝ)^102 * U * N := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hi

theorem power_bill (F : Provider (p^(d+1))) (z : WideJob p d b) (v : Request) :
    samples z v * volume z v * (ell z.val.n)^35 ≤ scanBill F z v := by
  have h : samples z v * (points z * rankAt z * (ell z.val.n)^35) ≤ sumScan F z v := by
    rw [← card_range (samples z v),← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ =>
      (floor_power (n:=z.val.n) (l:=v.width) (F.nonneg z.val.n)).trans (Nat.le_add_right ..)
  change _ ≤ v.groups*(extDegree p (samples z v)*sumScan F z v)
  rw [volume,Nat.mul_left_comm,Nat.mul_assoc v.groups,Nat.mul_assoc (samples z v)]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_left _ (SparseCount.extDegree_pos ..)))

end WideJob
end

end BSV2.RAM.Main.Job
