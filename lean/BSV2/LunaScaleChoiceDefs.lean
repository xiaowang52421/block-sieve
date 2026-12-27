import BSV2.LunaScaleBound

/-! The layer height and threshold, with bounds independent of the layer index. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Boundary
variable {X : Type} {Γ : Scope X} {a k : X → ℕ}

theorem Calc.log2Bound (ca : Calc Γ a) (ck : Calc Γ k) (hk : Short Γ.toFrame k)
    (h : ∀ x, a x < 2^k x) : Calc Γ (fun x => Nat.log 2 (a x)) := by
  have c := (Calc.const 2).clogBound (fun _ => by decide) (ca.add (.const 1)) ck hk
    (fun x => (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.succ_le_of_lt (h x)))
  apply (c.sub (.const 1)).congr
  intro x
  rcases Nat.eq_zero_or_pos (a x) with h₀|h₀
  · rw [h₀]; decide
  rw [log_eq_clog h₀,Nat.add_sub_cancel]

end BSV2.RAM.Gen

namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes
noncomputable section
variable {p d b : ℕ} [Fact p.Prime]

def heightJ (z : WideJob p d b) (j : ℕ) := deficit (points z) j

def betaJ (z : WideJob p d b) (j : ℕ) :=
  SparseCount.b0 (heightJ z j) (2*clockAt z) (ell z.val.n)

def sparseJ (z : WideJob p d b) (j : ℕ) :=
  H z.val.n < (heightJ z j)^2 ∧ 0 < betaJ z j ∧
    2^SparseCount.root (axes z) (ell z.val.n) (betaJ z j) ≤ axes z

theorem points_lt_height (z : WideJob p d b) : points z < 2^H z.val.n := by
  rw [number]
  exact Cost.period_cap z.val.design z.val.ok.resolution

theorem heightJ_le (z : WideJob p d b) (j : ℕ) : heightJ z j ≤ H z.val.n := by
  have hp : points z ≠ 0 := by rw [number]; exact (positive z).ne'
  have h := Nat.log_lt_of_lt_pow hp (points_lt_height z)
  unfold heightJ deficit
  omega

theorem betaJ_le (z : WideJob p d b) (j : ℕ) : betaJ z j ≤ H z.val.n :=
  (Nat.div_le_self ..).trans (heightJ_le z j)

end
end BSV2.RAM.Main.Job.WideJob
