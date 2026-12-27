import BSV2.LunaMovesGenericWork
import BSV2.LunaRateGenericMode

/-! Bounds the complete cold call by its startup and slice charges. -/
namespace BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode
open RAM RAM.Planes Tensor SparseCount Gen.Emit Cost
open Gen.Emit.Grid (total)
variable {b B L l a G f U n k R D j e q A₀ r price : ℕ} {α : ℝ}
variable {I : Fin G → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {E : Type} {P : Bank.Plan b}

theorem generic_time (op : Slice.Mode) (w : ∀ i, I i → ℤ)
    (h : Slice.Bounds P B L l a G f (total I) U n k R D j e)
    (hp : Bank.Paid P A₀ α) (hα : 0 ≤ α)
    (hf : 112 ≤ e^q) (he : 5 ≤ e)
    (hc : (2*n)*adjustedRate b U A₀ ≤ e^q)
    (hr : setup b G (total I) U (2*n)+116 ≤ r) (ht : price ≤ r)
    (A : ∀ i, ℕ → Sync.Tick E (I i)) :
    6+price+(siteOverhead k (total I) U+tagTime n+
      op.measured P A w a f U n k D j e) ≤
      10*(r+k*op.transform U e (q+1) α w D j+1) := by
  have ht' : tagTime n+46 ≤ setup b G (total I) U (2*n)+116 := by
    have hc' := Nat.mul_le_mul_left (2*n)
      (show 24 ≤ buildCharge b G (total I) U by unfold buildCharge; omega)
    unfold tagTime setup
    omega
  have hu : upfront b G (total I) U n ≤ 3*r := by
    unfold upfront
    omega
  have hm := op.table_bound w h hp hα hc A
  have hi := op.invoice (b:=b) (n:=n) (k:=k) (q:=q) (α:=α) (D:=D) (j:=j)
    w h.order h.size hα hf he
  have hs : siteOverhead k (total I) U+tagTime n+op.measured P A w a f U n k D j e ≤
      3*r+k*op.transform U e (q+1) α w D j :=
    ((Nat.add_le_add_left hm _).trans hi).trans (Nat.add_le_add_right hu _)
  omega

end BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory.Slice.Mode

