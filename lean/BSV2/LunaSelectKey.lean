import BSV2.LunaSelectDetect

/-! Compute a destination for each physical address. The extra destination
absorbs addresses outside the two tails. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]

def outlierKey (z : WideJob p d b) (v : Request) (β i : ℕ) :=
  if hi : i < z.val.P.N then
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
    j.val ∈ (range z.val.P.N).image (outlierKey z v β) ↔ j ∈ outlierCodes z v β := by
  constructor
  · rintro hj
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    let k : Fin z.val.P.N := ⟨i,mem_range.mp hi⟩
    have he' : (if access z k ∈ outliers z v β then (chart z k).val else points z) = j.val := by
      have e : outlierKey z v β i = j.val := he
      unfold outlierKey at e
      split at e
      · next h =>
        change (if access z k ∈ outliers z v β then (chart z k).val else points z) = j.val at e
        exact e
      · next h => exact (h (mem_range.mp hi)).elim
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
    split
    · next h =>
      change (if access z k ∈ outliers z v β then (chart z k).val else points z) = j.val
      simpa only [hk,hx,↓reduceIte] using congrArg Fin.val ((chart z).apply_symm_apply j)
    · next h => exact (h k.isLt).elim

variable {Ξ : Scope X} {u : X → WideJob p d b} {q : X → Request} {s : X → ℕ}

theorem outlierKey_table (link : Link (wideEnv p d b) Ξ u)
    (clock : Calc Ξ (fun y => (q y).ref)) (before : ∀ y, (q y).ref < clockAt (u y))
    (bound : Calc Ξ s)
    (size : Calc Ξ (fun y => points (u y))) :
    Table Ξ (fun y => (u y).val.P.N) (fun y => outlierKey (u y) (q y) (s y)) := by
  intro Y Δ f t i ci hi
  let R : ∀ y, Fin (u (f y)).val.P.N := fun y => ⟨i y,hi y⟩
  have detect := outliers_detect (u:=fun y => u (f y)) (q:=fun y => q (f y))
    (link.trans t) (clock.scope t) (fun y => before _) (bound.scope t) (R:=R) ci
  have cn : Calc (wideEnv p d b) (fun z => z.val.P.N) := settings.period
  have hc := (((((kit (p:=p) (d:=d) (b:=b)).table cn).scope link).scope t)).get ci hi
  have hc' : Calc Δ (fun y => (chart (u (f y)) (R y)).val) := by
    apply hc.congr
    intro y
    have hi' : i y < ((settings (p:=p) (d:=d) (b:=b)).design d (u (f y))).layout.N := hi y
    simp only [Bundle.Kit.indices,hi',↓reduceDIte]
    rfl
  apply (detect.ite hc' (size.scope t)).congr
  intro y
  simp only [outlierKey,hi y,↓reduceDIte]
  rfl

end WideJob
end
end BSV2.RAM.Main.Job
