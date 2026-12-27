import BSV2.RAMSampleCommit

/-! The physical copies are charged against the first sweep of a scan.
The cold term is independent of the number of packed evaluations. -/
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

open SparseCount (scan denseCap)

theorem floor_span {n U N l : ℕ} {α : ℝ} (ha : 0≤α) :
    N*U ≤ denseCap U (ell n) 102 α N l := by
  apply Nat.le_floor
  rw [Nat.cast_mul,mul_comm (N:ℝ)]
  have a : (1:ℝ) ≤ (ell n:ℝ)^102 := one_le_pow₀ (by exact_mod_cast ell_pos n)
  have b : (1:ℝ) ≤ ((l:ℝ)+1)^α := Real.one_le_rpow (by simp) ha
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg U) a)
    (Nat.cast_nonneg N)).trans (le_mul_of_one_le_right (by positivity) b)

variable {q : X → Request} {z : WideJob p d b} {v : Request} {m w : Mem}
  [Fact (1<p^(d+1))]

def bill (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :=
  z.val.cold h + v.groups * scan (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
    (scores z v) (ell z.val.n) v.width v.band

theorem copies (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    volume z v ≤ bill F h z v := by
  unfold bill scan
  exact (Nat.mul_le_mul_left v.groups ((floor_span (n:=z.val.n) (l:=v.width)
    (F.nonneg z.val.n)).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)

theorem cost_ok (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :
    expense .scan F h z v+volume z v+1 ≤ (bill F h z v+1)*4 := by
  have h₀ := copies F h z v
  have h₁ : z.val.cold h ≤ bill F h z v := Nat.le_add_right ..
  change (z.val.cold h+volume z v)+bill F h z v+volume z v+1 ≤ _
  omega

end WideJob
end

end BSV2.RAM.Main.Job
