import BSV2.RAMEdgeTotal
import BSV2.LunaEdgesPlate

/-! The physical scan adds the good part in the forward direction and the transposed good matrix in the reverse direction. -/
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
variable {addr size : X → ℕ} {U : ∀ y, Finset (AddressAt (u y))}

def normalPlate (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (M : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) : Plate z := fun g o l =>
  if adj then (Row.goodMatrix P β M S).transpose.mulVec (fun i => D g i l) o
  else Row.goodPart P β M S (fun i => D g i l) o

theorem normalPlate_eq (adj : Bool) (z : WideJob p d b) (P : AxisPlan z) (β : ℕ)
    (M : MapAt z) (S : Finset (AddressAt z)) (D : Plate z) :
    edgePlateSum adj z P β M S D = normalPlate adj z P β M S D := by
  rw [edgePlateSum_eq]
  funext g o l
  unfold normalPlate
  split
  · exact congrFun (Row.edgeReverse_eq (β:=β) (code z) P M S (fun i => D g i l)) o
  exact congrFun (Row.edgeForward_eq (β:=β) (code z) P M S (fun i => D g i l)) o

theorem EdgeSpace.normal (E : EdgeSpace Γ u src dst loc D)
    (adj : Bool) (N : Enumeration Γ u P M s)
    (F : Bitmap Γ u addr dst (fun i => extent (u i)) loc U) :
    Accrues Γ u dst loc (fun i => scanFee (u i) (s i) (U i) (u i).val.packs)
      (fun i => normalPlate adj (u i) (P i) (s i) (M i) (U i) (D i)) :=
  (E.total adj N F).congr (fun _ => normalPlate_eq ..)

end WideJob
end

end BSV2.RAM.Main.Job
