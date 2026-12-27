import BSV2.LunaSelectSigns

/-! Both signed tails, in the original address order and in the coded order. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]

def outliers (z : WideJob p d b) (v : Request) (β : ℕ) :=
  SparseCount.above (scores z {v with neg:=false}) univ β ∪
    SparseCount.above (scores z {v with neg:=true}) univ β

def outlierLayer (z : WideJob p d b) (v : Request) :
    SparseCount.Layer ((engine p d b).grid z) :=
  Tensor.pairPlan (Grid.Clock.pairs ((engine p d b).reference z v.ref))

theorem outliers_eq_abnormal (z : WideJob p d b) (v : Request) (β : ℕ) :
    outliers z v β = SparseCount.abnormal (outlierLayer z v) β := by
  apply Finset.ext
  intro x
  rw [SparseCount.abnormal_iff (P:=outlierLayer z v) rfl]
  simp only [outliers,mem_union,scores_neg]
  rfl

def outlierCodes (z : WideJob p d b) (v : Request) (β : ℕ) : Finset (Fin (points z)) :=
  (outliers z v β).map (code z).toEmbedding

omit [Fact (1<p^(d+1))] in
theorem outlier_key_eq (z : WideJob p d b) (i : Fin z.val.P.N) :
    code z (access z i) = chart z i := rfl

end WideJob
end
end BSV2.RAM.Main.Job

