import BSV2.LunaSpaceAPROverrunSum
import BSV2.LunaScaleAPRImprimitiveChange
import BSV2.LunaScaleAPRImprimitiveRoom

/-! Sum the losses of the induced characters using the common Chebyshev budget. -/
namespace BSV2.Primes
open Chebyshev
noncomputable section

theorem overrun_le {W X b : ℕ} (hX : X=2^(2*b)) (hx : 7≤X)
    (hw : 128*W*(2*b)≤2^b) (hp : 0<W) :
    overrun X W ≤ (∑ c ∈ W.divisors, bill X c) + (X:ℝ)/16 := by
  let : NeZero W := ⟨hp.ne'⟩
  have he : 0 ≤ 2*(θ W + (ψ X - θ X)) :=
    mul_nonneg (by norm_num) (add_nonneg (theta_nonneg _) (sub_nonneg.mpr (theta_le_psi _)))
  exact (overrun_le_of_change X W he
    (fun _ _ hc χ => twisted_change_bound hc χ)).trans
      (add_le_add (le_refl _) (imprimitive_room hX hx hw))

end
end BSV2.Primes
