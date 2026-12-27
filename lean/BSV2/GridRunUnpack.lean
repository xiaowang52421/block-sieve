import BSV2.GridRunOriginal

/-! The physical clock acts by the original tensor product, including on a base-ring transpose. The time comparison uses the original volume. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

open Job Job.WideJob SparseCount Tensor.Padding
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open Tensor (Piece pieces1)
variable {p d : ℕ}
open FiniteWords

namespace Original
variable [Fact (1 < p^(d+1))] (A : Original p d)

def matrix (i : A.index) (rev : Bool) :=
  oriented rev ((A.field.basis i).expandMatrix (Tensor.product (Tensor.chain (A.ops i))))

theorem action (i : A.index) (rev : Bool) (D : Batch (A.data i))
    (j : Fin (A.data i).r) (o : Coordinates (A.data i)) :
    (productMap (A.job i) rev).mulVec (A.pull i D j) (A.liftSite i o) =
      (A.matrix i rev).mulVec (D j) o := by
  have hr := Input.padGrid_action (A.data i) (pieces1 (A.ops i)) (A.field.basis i) rev
    (D j) (A.liftSite i o)
  rw [Tensor.chain_pieces1] at hr
  exact hr.trans (congrArg ((A.matrix i rev).mulVec (D j)) (A.lower_lift_site i o))

def output (i : A.index) (rev : Bool) (j : Fin (A.data i).r) (o : Coordinates (A.data i)) :=
  wordAddress (A.job i) (resultSlot rev) j (A.liftSite i o)

def correct (i : A.index) (rev : Bool) (D : Batch (A.data i)) (m : Mem) : Prop :=
  ∀ (j : Fin (A.data i).r) (o : Coordinates (A.data i)),
    (rev = false ∨ o.1 ∈ (A.data i).support) → ∀ a : ZMod (p^(d+1)),
    (m (A.output i rev j o)).testBit (a.val*(A.data i).lanes+(laneIndex (A.job i) j).val) =
      true ↔ (A.matrix i rev).mulVec (D j) o = a

theorem correct_of_returns (i : A.index) {rev : Bool} {D : Batch (A.data i)} {m : Mem}
    (h : returns (A.job i) rev (A.pull i D) m) : A.correct i rev D m := by
  intro j o ho a
  have hs : rev = false ∨ (A.liftSite i o).1 ∈ (A.job i).val.P.support := by
    rw [A.support_iff, A.lower_lift_site]
    exact ho
  exact (h j (A.liftSite i o) hs a).trans (by rw [A.action])

def time (i : A.index) (α : ℝ) (k : ℕ) :=
  let x := A.data i
  (ell x.n:ℝ)^k * (x.N:ℝ) * (x.U:ℝ) * (x.r:ℝ) *
    min ((H x.n:ℝ)^α) (((H x.n:ℝ)/(1+(x.h:ℝ)))^(2*α)) / (H x.n:ℝ)

theorem original_time (i : A.index) (α : ℝ) (k : ℕ) :
    paperTime α k (A.job i) = A.time i α k := by
  have hn : points (A.job i) = (A.data i).N := Input.padGrid_N _ _
  rw [paperTime_eq_min,hn]
  rfl

end Original

end

end BSV2.RAM.GridRun
