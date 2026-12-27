import BSV2.AppendixGridLayout
import BSV2.ShearConvert

/-! Width bounds for the retained cubes and the sum of width-indexed budgets. -/
namespace BSV2.Appendix.Gen.Emit.Bank

open Finset SparseCount
noncomputable section

def denseK (g V : ℕ) := min g (Nat.log 2 V)

theorem denseK_pow (g V : ℕ) (hV : 0 < V) : 2^(denseK g V) ≤ V :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right ..)).trans
    (Nat.pow_log_le_self 2 (by omega))

theorem geom_two_le (q : ℕ) : (∑ k ∈ range q, 2^k) ≤ 2^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, pow_succ]
    omega

theorem denseK_sum (g V d : ℕ) (hV : 0 < V) :
    (∑ k ∈ range (denseK g V + 1), 2^k * (k+2)^d) ≤
      2*V*(g+2)^d := by
  calc
    _ ≤ ∑ k ∈ range (denseK g V + 1), 2^k * (g+2)^d := by
      apply sum_le_sum
      intro k hk
      have hkg : k ≤ g := (Nat.le_of_lt_succ (mem_range.mp hk)).trans (min_le_left ..)
      gcongr
    _ = (∑ k ∈ range (denseK g V + 1), 2^k) * (g+2)^d := by rw [sum_mul]
    _ ≤ 2^(denseK g V + 1)*(g+2)^d := Nat.mul_le_mul_right _ (geom_two_le _)
    _ ≤ _ := by
      rw [pow_succ]
      have h := denseK_pow g V hV
      exact Nat.mul_le_mul_right _ (by omega)

open BSV2.Appendix.Gen.Emit.Grid
variable {G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable (D : BSV2.Appendix.Gen.Emit.Grid.Layout I) {J : Finset (Fin G)} {g : ℕ}

theorem layout_width_pow_le (z : D.Node) : 2^dim D.pairs z.val ≤ D.V := by
  change D.scale z.val ≤ D.V
  rw [← D.mass_eq]
  exact single_le_sum (fun _ _ => Nat.zero_le _) z.property

theorem layout_width_le (hc : confined D.pairs J) (hg : J.card ≤ g) (z : D.Node) :
    dim D.pairs z.val ≤ denseK g D.V := by
  have hlog : dim D.pairs z.val ≤ Nat.log 2 D.V :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (layout_width_pow_le D z)
  exact le_min ((dim_le hc z.val).trans hg) hlog

end
end BSV2.Appendix.Gen.Emit.Bank


