import BSV2.GenCodeChain
import BSV2.Vandermonde

/-! Allow one extra dimension so every evaluation point is a power of the same unit, even at a power of the characteristic. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

namespace Curve
open Polynomial Supply Lifting SparseCount
noncomputable section

def dim (p s : ℕ) := Nat.clog p (s+2)
def period (p s : ℕ) := p^dim p s - 1

theorem dim_pos (p s : ℕ) [hp : Fact p.Prime] : 0<dim p s :=
  Nat.clog_pos hp.out.one_lt (by omega)

theorem fits (p s : ℕ) [hp : Fact p.Prime] : s < period p s := by
  have h := Nat.le_pow_clog hp.out.one_lt (s+2)
  unfold period dim
  omega

theorem dim_le (p s : ℕ) [hp : Fact p.Prime] : dim p s ≤ extDegree p s+1 := by
  apply Nat.clog_le_of_le_pow
  have h := extDegree_cover hp.out.two_le s
  have h₂ := hp.out.two_le.trans (Nat.le_self_pow (extDegree_pos p s).ne' p)
  rw [pow_succ]
  exact (show s+2 ≤ p^extDegree p s*2 by omega).trans
    (Nat.mul_le_mul_left _ hp.out.two_le)

theorem size_le (p s : ℕ) [hp : Fact p.Prime] : p^dim p s ≤ p*(s+2) := by
  have h := Nat.pow_pred_clog_lt_self p (show 1<s+2 by omega)
  calc
    _ = p*p^(dim p s - 1) := by rw [← pow_succ',Nat.sub_add_cancel (dim_pos p s)]
    _ ≤ _ := Nat.mul_le_mul_left p h.le

end
end Curve

end BSV2.RAM.Gen
