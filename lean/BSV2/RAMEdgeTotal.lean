import BSV2.RAMEdgeRun

/-! The loop nest computes exactly the multidimensional sum, independently of the choice of decision procedures in its specification. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

open SparseCount (choices codeDecode)
open scoped Classical
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}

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

theorem EdgeSpace.total (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U) :
    Accrues Γ u dst loc (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i => edgePlateSum adj (u i) (P i) (s i) (M i) (U i) (D i)) :=
  (E.scan adj N F).congr (fun _ => scanned_eq ..)

end WideJob
end

end BSV2.RAM.Main.Job
