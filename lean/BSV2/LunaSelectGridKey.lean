import BSV2.LunaSelectGridDetect

/-! A table of exceptional physical addresses, with the length as the sentinel. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Ξ : Scope X} {u : X → WideJob p d b} {q : X → Request} {s : X → ℕ}

def outlierKey (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  if hi : i < points z then
    if access z ⟨i,hi⟩ ∈ outliers z v β then (chart z ⟨i,hi⟩).val else points z
  else points z

theorem outlierKey_le (z : WideJob p d b) (v : Request) (β i : ℕ) :
    outlierKey z v β i ≤ points z := by
  unfold outlierKey
  split
  · split
    · exact (chart z _).isLt.le
    · exact le_rfl
  · exact le_rfl

theorem outlierKey_mem (z : WideJob p d b) (v : Request) (β : ℕ) (j : Fin (points z)) :
    j.val ∈ (range (points z)).image (outlierKey z v β) ↔ j ∈ outlierCodes z v β := by
  constructor
  · intro hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    let k : Fin (points z) := ⟨i,mem_range.mp hi⟩
    have he' : (if access z k ∈ outliers z v β then (chart z k).val else points z) = j.val := by
      have e : outlierKey z v β i = j.val := he
      unfold outlierKey at e
      simpa only [mem_range.mp hi,↓reduceDIte] using e
    by_cases hk : access z k ∈ outliers z v β
    · simp only [hk,↓reduceIte] at he'
      exact mem_map.mpr ⟨access z k,hk,(outlier_key_eq z k).trans (Fin.ext he')⟩
    · simp only [hk,↓reduceIte] at he'
      exact (Nat.ne_of_lt j.isLt he'.symm).elim
  · intro hj
    obtain ⟨x,hx,he⟩ := mem_map.mp hj
    let k := (chart z).symm j
    have hk : access z k = x := (code z).injective
      ((outlier_key_eq z k).trans (((chart z).apply_symm_apply j).trans he.symm))
    apply mem_image.mpr
    refine ⟨k.val,mem_range.mpr k.isLt,?_⟩
    unfold outlierKey
    simp only [k.isLt,↓reduceDIte]
    change (if access z k ∈ outliers z v β then (chart z k).val else points z) = j.val
    simpa only [hk,hx,↓reduceIte] using congrArg Fin.val ((chart z).apply_symm_apply j)

theorem outlierKey_table (link : Link (wideEnv p d b) Ξ u)
    (clock : Calc Ξ (fun y => (q y).ref)) (before : ∀ y, (q y).ref < clockAt (u y))
    (bound : Calc Ξ s) (size : Calc Ξ (fun y => points (u y))) :
    Table Ξ (fun y => points (u y)) (fun y => outlierKey (u y) (q y) (s y)) := by
  intro Y Δ f t i ci hi
  let R : ∀ y, Fin (points (u (f y))) := fun y => ⟨i y,hi y⟩
  have detect := outliers_detect (u:=fun y => u (f y)) (q:=fun y => q (f y))
    (link.trans t) (clock.scope t) (fun y => before _) (bound.scope t) (R:=R) ci
  apply (detect.ite ci (size.scope t)).congr
  intro y
  simp only [outlierKey,hi y,↓reduceDIte]
  rfl

end
end BSV2.RAM.GridRun.Job.WideJob
