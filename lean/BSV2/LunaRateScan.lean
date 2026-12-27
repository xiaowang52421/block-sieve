import BSV2.RAMPassFee
import BSV2.RAMPlateLayout

/-! Bound the executed scan charge by the packed charge at the same scale. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Gen
open SparseCount
variable {p d b : ℕ} [Fact p.Prime] [Fact (1 < p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}
noncomputable section

theorem scanBill_le_scalePacked (F : Provider (p^(d+1))) (f : ℕ → ℕ → ℕ)
    (e : AtScale z v β i) (hg : v.groups = groupCount z (blockCount z v β)) :
    3*scanBill F z v ≤ SparseCount.scalePacked
      (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) f (scores z v)
      (H z.val.n) (ell z.val.n) β i (rankAt z) z.val.P.r (p^(d+1)) p 102 := by
  have hs : SparseCount.scanWork (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
      (scores z v) (ell z.val.n) v.width p ≤
      SparseCount.group (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) f
        (scores z v) (ell z.val.n) β i (rankAt z) p 102 := by
    rw [e.width]
    unfold SparseCount.group
    dsimp only
    exact Nat.le_add_left ..
  calc
    _ = v.groups*(3*SparseCount.scanWork
        (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n))
        (scores z v) (ell z.val.n) v.width p) := by unfold scanBill; ring
    _ ≤ v.groups*(3*SparseCount.group
        (denseCap (rankAt z) (ell z.val.n) 102 (F.alpha z.val.n)) f
        (scores z v) (ell z.val.n) β i (rankAt z) p 102) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by
      rw [hg]
      unfold groupCount blockCount SparseCount.scalePacked SparseCount.packed
      rw [e.width]
      rfl

end
end BSV2.RAM.Main.Job.WideJob



