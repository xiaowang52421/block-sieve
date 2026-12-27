import BSV2.LunaSelectGridCount
import BSV2.GridRunRequest

/-! Cost of scanning every address and trying each candidate at marked addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Cost Boundary SparseCount Finset
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {p d : ℕ} {b : Family p d}
noncomputable section

def scanFee (z : WideJob p d b) (β : ℕ) (S : Finset (AddressAt z)) (r : ℕ) :=
  points z + S.card * moveCount z β * (r+1)

theorem scanFee_exact (z : WideJob p d b) (β : ℕ) (S : Finset (AddressAt z)) (r : ℕ) :
    (∑ a : Fin (points z), ((if (code z).symm a ∈ S then
      ∑ _ : Fin (moveCount z β), (r+1) else 0)+1)) = scanFee z β S r := by
  have he : (∑ a : Fin (points z),
      ((if (code z).symm a ∈ S then moveCount z β*(r+1) else 0)+1)) =
      points z + S.card * (moveCount z β*(r+1)) := by
    rw [sum_add_distrib, Equiv.sum_comp (code z).symm
      (fun i => if i ∈ S then moveCount z β*(r+1) else 0), ← sum_filter]
    simp [Nat.add_comm]
  simpa [scanFee, Nat.mul_assoc] using he

end
end BSV2.RAM.GridRun.Job.WideJob

