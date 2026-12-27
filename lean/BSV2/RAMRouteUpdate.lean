import BSV2.RAMRoutePair
import BSV2.RAMRouteOdd

/-! Consume the exceptional plate before reusing its slot for the normal transform. Copying the normal result back is charged as well. -/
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

variable {C C' C'' : ∀ y, Buffers (u y)}
variable {j i : X → ℕ} {a k : ℕ} {rev : Bool}
variable [Fact (1<p^(d+1))]

theorem Meter.updateForward (M : Meter Γ u F c j) (hi : Frozen Γ i)
    (he : ∀ y, i y < (sectionProgram (u y)).length)
    (D B A E : ∀ y, Plate (u y)) :
    Transition Γ u false j
      (fun y => putAt (low (frontBank (u y) (D y) (B y) (A y))) 3 (E y))
      (fun y => frontBank (u y) (D y) (B y + E y)
        (normalAt (u y) false (j y) (i y) (he y) (A y))) (fun y => pieceFee F (u y) (j y)) := by
  let N y := normalAt (u y) false (j y) (i y) (he y) (A y)
  let C₁ y := putAt (low (frontBank (u y) (D y) (B y) (A y))) 3 (E y)
  let C₂ y := putAt (C₁ y) 1 (B y + E y)
  let C₃ y := putAt (C₂ y) 3 (N y)
  have add := M.add (rev:=false) (C:=C₁) (D:=E) (A₀:=B)
    (by decide : 3<8) (by decide : 1<8) (by decide) (fun _ => rfl) (fun _ => rfl)
  have normal := M.writeNormal (C:=C₂) (D:=A) false (by decide : 2<8)
    (by decide : 3<8) (by decide) hi he (fun _ => rfl)
  have copy := M.copy (rev:=false) (C:=C₃) (D:=N) (by decide : 3<8)
    (by decide : 2<8) (by decide) (fun _ => rfl)
  exact ((add.chain normal).chain copy).keep_bank (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end WideJob
end

end BSV2.RAM.Main.Job
