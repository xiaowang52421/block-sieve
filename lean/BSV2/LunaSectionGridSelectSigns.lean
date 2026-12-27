import BSV2.LunaSectionGridSelectPortion

/-! Combine the two disjoint signed tails in either orientation. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β : ℕ}

theorem scores_neg (z : WideJob p d b) (v : Request) :
    scores z {v with neg:=true} = SparseCount.signed (scores z {v with neg:=false}) true := rfl

theorem portion_union (z : WideJob p d b) (v : Request) (adj : Bool)
    (S T : Finset (Site z)) (hst : Disjoint S T) (D : Plate z) :
    portion z v adj S D + portion z v adj T D = portion z v adj (S ∪ T) D := by
  have hpick (f : Site z → ZMod (p^(d+1))) :
      Row.pick S f + Row.pick T f = Row.pick (S ∪ T) f := by
    funext x
    by_cases hx : x ∈ S
    · have ht := Finset.disjoint_left.mp hst hx
      simp [Row.pick, hx, ht]
    · simp [Row.pick, hx]
  funext g x l
  cases adj with
  | false =>
    exact congrFun (hpick ((action z v).mulVec (fun y => D g y l))) x
  | true =>
    have h := congrArg ((action z v).transpose.mulVec) (hpick (fun y => D g y l))
    rw [Matrix.mulVec_add] at h
    exact congrFun h x

private theorem strip_tails_grid {G e β : ℕ} {I : Fin G → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (P : SparseCount.Layer I) (hs : P.shear = true) :
    Disjoint (Coding.strip e (SparseCount.above P.w univ β))
      (Coding.strip e (SparseCount.above (SparseCount.signed P.w true) univ β)) ∧
      Coding.strip e (SparseCount.above P.w univ β) ∪
        Coding.strip e (SparseCount.above (SparseCount.signed P.w true) univ β) =
          Coding.strip e (SparseCount.abnormal P β) := by
  have hd : Disjoint (SparseCount.above P.w univ β)
      (SparseCount.above (SparseCount.signed P.w true) univ β) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rw [SparseCount.above,mem_filter] at hx
    rw [SparseCount.above,mem_filter,SparseCount.signed_true,SparseCount.score_neg] at hy
    omega
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (Coding.strip_mem.mp hx) (Coding.strip_mem.mp hy)
  · apply Finset.ext
    intro x
    simp only [mem_union,Coding.strip_mem]
    exact (SparseCount.abnormal_iff hs).symm

theorem sum_portions_abnormal (z : WideJob p d b) (v : Request) (adj : Bool)
    (P : SparseCount.Layer ((engine p d b).grid z))
    (hs : P.shear = true) (hw : P.w = scores z {v with neg:=false})
    (β : ℕ) (hb : 0 < β) (hr : 2^(SparseCount.root (axes z) (ell z.val.n) β) ≤ axes z)
    (D : Plate z) :
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z {v with neg:=false} adj (targets z {v with neg:=false} β i) D) +
    (∑ i ∈ SparseCount.validScales (axes z) (ell z.val.n) β,
      portion z {v with neg:=true} adj (targets z {v with neg:=true} β i) D) =
      portion z v adj (Coding.strip (rankAt z) (SparseCount.abnormal P β)) D := by
  rw [sum_portion_above z {v with neg:=false} adj β hb hr D,
      sum_portion_above z {v with neg:=true} adj β hb hr D]
  change portion z v adj
      (Coding.strip (rankAt z) (SparseCount.above (scores z {v with neg:=false}) univ β)) D +
    portion z v adj
      (Coding.strip (rankAt z) (SparseCount.above (scores z {v with neg:=true}) univ β)) D = _
  simp only [scores_neg, ← hw]
  obtain ⟨hd,hu⟩ := strip_tails_grid (e:=rankAt z) P hs
  exact (portion_union z v adj _ _ hd D).trans (congrArg (fun T => portion z v adj T D) hu)

end
end BSV2.RAM.GridRun.Job.WideJob