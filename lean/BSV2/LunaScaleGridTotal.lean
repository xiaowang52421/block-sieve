import BSV2.LunaScaleGridScan

/-! The executed nested loops equal the multidimensional grid sum. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit BSV2.SparseCount Finset
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {u : X → WideJob p d b} {src dst loc addr s : X → ℕ}
variable {D : ∀ i, Plate (u i)} {P : ∀ i, AxisPlan (u i)} {M : ∀ i, MapAt (u i)}
variable {U : ∀ i, Finset (AddressAt (u i))}
theorem compatible_if {A : Type} {p : Prop} {d e : Decidable p} {x y z : A} (h : x=y) :
    @ite A p d x z = @ite A p e y z := by
  cases Subsingleton.elim d e
  rw [h]

theorem scanned_eq (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (M : MapAt z)
    (β : ℕ) (S : Finset (AddressAt z)) (D : Plate z) :
    scanned adj z P M β S D = edgePlateSum adj z P β M S D := by
  unfold scanned edgePlateSum
  refine sum_congr rfl ?_
  intro a _
  unfold selectedBlock
  refine compatible_if ?_
  unfold sourceBlock
  refine sum_congr rfl ?_
  intro w _
  unfold contribution
  exact compatible_if rfl

variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

theorem EdgeSpace.total [hp : Fact p.Prime] (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U) :
    Accrues Γ u dst loc (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i => edgePlateSum adj (u i) (P i) (s i) (M i) (U i) (D i)) :=
  (E.scan adj N F).congr (fun _ => scanned_eq ..)

end
end BSV2.RAM.GridRun.Job.WideJob
