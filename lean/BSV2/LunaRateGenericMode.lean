import BSV2.AppendixScaleFactorySliceInvoice
import BSV2.LunaRateGenericRun

/-! Uniform invoice for the measured command, with an external startup budget.
The scan remains the existing two-portion scan. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode
open Finset RAM RAM.Planes Tensor SparseCount Gen.Emit
open Gen.Emit.Grid (total)

variable {b B L l a G F U n k R D j ell q A₀ R₀ : ℕ} {α : ℝ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {E : Type} {P : Bank.Plan b}

theorem generic_measured_bound (op : Slice.Mode) (w : ∀ i, I i → ℤ)
    (h : Slice.Bounds P B L l a G F (total I) U n k R D j ell)
    (hp : Bank.Paid P A₀ α) (hα : 0 ≤ α)
    (he : 112 ≤ ell^q) (hbig : 5 ≤ ell)
    (hcost : (2*n)*adjustedRate b U A₀ ≤ ell^q)
    (hR : setup b G (total I) U (2*n)+116 ≤ R₀)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    op.measured P A w a F U n k D j ell ≤
      3*(R₀+k*op.transform U ell (q+1) α w D j) := by
  have ht : tagTime n+46 ≤ setup b G (total I) U (2*n)+116 := by
    have hc := Nat.mul_le_mul_left (2*n)
      (show 24 ≤ buildCharge b G (total I) U by unfold buildCharge; omega)
    unfold tagTime setup
    omega
  have hu : upfront b G (total I) U n ≤ 3*R₀ := by
    unfold upfront
    omega
  have hi := op.invoice (b:=b) (n:=n) (k:=k) (q:=q) (α:=α) (D:=D) (j:=j) w h.order h.size hα he hbig
  have hm := op.table_bound w h hp hα hcost A
  have hm' : op.measured P A w a F U n k D j ell ≤
      siteOverhead k (total I) U+tagTime n+op.table b U n k ell q α w D j := by omega
  exact (hm'.trans hi).trans (by omega)

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode

