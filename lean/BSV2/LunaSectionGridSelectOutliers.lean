import BSV2.LunaSectionGridSelectSigns

/-! The two signed tails are the exceptional addresses of the shear. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset
noncomputable section
variable {p d : ℕ} {b : Family p d}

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

theorem outlier_key_eq (z : WideJob p d b) (i : Fin z.val.P.N) :
    code z (access z i) = chart z i := (code z).apply_symm_apply i

end
end BSV2.RAM.GridRun.Job.WideJob