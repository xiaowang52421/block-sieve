import BSV2.GridRunTensor

/-! The analytic hypotheses choose a size threshold and an exponent uniformly, before the varying input, the local tables or the arrays. -/
namespace BSV2.RAM.GridRun
open Cost Boundary Appendix.Gen.Emit Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Polynomial Finset
noncomputable section

open Job Job.WideJob SparseCount Tensor.Padding
open Appendix.Product.Machine.Scale.Compact.Chain (oriented)
open Tensor (Piece pieces1)
variable {p d : ℕ}
open Filter
variable [Fact p.Prime] [Fact (1 < p^(d+1))]

def SparseBound (p d : ℕ) [Fact (1 < p^(d+1))] (α K : ℝ) (k : ℕ) : Prop :=
  ∃ C n₀ : ℕ, ∀ (X : Type) (x : X → Input p d) (ps : ∀ i, Layers (x i)) (L : X → ℕ)
    (hne : ∀ i j, Nonempty ((x i).I j)),
    (∀ i, n₀ ≤ (x i).n) →
    (∀ i, Input.UnpaddedBounds K k (L i) (x i) (pieces1 (ps i))) →
    ∃ hs : ∀ i, ((x i).padGrid (pieces1 (ps i))).Size C C,
    ∀ (field : Ext (paddedDomain x (fun i => pieces1 (ps i)) C C hs).scope (fun i => (x i).Q))
      (atlas : Atlas (paddedDomain x (fun i => pieces1 (ps i)) C C hs).scope (fun i => (x i).keys))
      (tables : LocalTables atlas field ps) (rev : Bool),
      (Original.mk X x ps hne C C hs field atlas tables).Algorithm rev α

omit [Fact p.Prime] in
theorem sparse_bound_of_program {α K : ℝ} (k : ℕ) (hK : 0 ≤ K)
    (run : ∀ A : Original p d, ∀ rev, A.Algorithm rev α) : SparseBound p d α K k := by
  obtain ⟨C,hC⟩ := Input.padGrid_size1 (p:=p) (d:=d) K k hK
  obtain ⟨n₀,h⟩ := eventually_atTop.1 hC
  refine ⟨C+1,n₀,?_⟩
  intro X x ps L hne hn hs
  refine ⟨fun i => h _ (hn i) (x i) (L i) (ps i) rfl (hne i) (hs i),?_⟩
  intro field atlas tables rev
  exact run _ rev

theorem sparse_bound {α K : ℝ} (k : ℕ) (hK : 0 ≤ K)
    (hl : 1/2 < α) (hu : α ≤ 1) : SparseBound p d α K k :=
  sparse_bound_of_program k hK fun A rev => A.sparse_tensor rev hl hu

theorem sparse_bound_of_shear [NeZero (p^(d+1))] {α K : ℝ} (k : ℕ) (hK : 0 ≤ K)
    (hl : 1/2 ≤ α) (hu : α ≤ 1) (U : Bank.UniformShear (p^(d+1)) α) :
    SparseBound p d α K k :=
  sparse_bound_of_program k hK fun A rev => A.sparse_of_shear rev hl hu U

end

end BSV2.RAM.GridRun
