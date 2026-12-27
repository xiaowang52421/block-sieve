import BSV2.RAMDotIndexed
import BSV2.RAMBatchMemory

/-! Flattening and unflattening preserve the cost summed over physical sites. The bound counts every group and basis coordinate. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes Finset
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a n m R : X → ℕ} {v w : ∀ x, V b (L x)} {r : X → ZMod b}

namespace RowMem

theorem sum_pair {m n : ℕ} (f : Fin m → Fin n → ℕ) :
    (∑ i : Fin (m*n), f i.divNat i.modNat) = ∑ u, ∑ v, f u v := by
  rw [← Fintype.sum_prod_type' f]
  exact (finProdFinEquiv.symm.sum_comp (fun p : Fin m × Fin n => f p.1 p.2))

theorem sum_site {N : ℕ} (k U : ℕ) (f : Fin N → ℕ) :
    (∑ i : Fin (k*(N*U)), (f i.modNat.divNat+1)) = k*(∑ j, (f j+1))*U := by
  rw [sum_pair (fun _ : Fin k => fun v : Fin (N*U) => f v.divNat+1)]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  rw [sum_pair (fun j : Fin N => fun _ : Fin U => f j+1)]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  ac_rfl

end RowMem

end BSV2.RAM
