import BSV2.RAMFrontStep

/-! Walk the complete emitted program once and retain every frontier required when traversing the transpose in reverse order. -/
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

variable {rev : Bool} {base i j : X → ℕ}
variable [Fact (1<p^(d+1))]

def rowFee (F : Provider (p^(d+1))) (z : WideJob p d b) (rev : Bool) (j : ℕ) :=
  ∑ i ∈ range (sectionProgram z).length, (allowanceAt F z rev j i + 1)

theorem SparseLayer.rows (L : SparseLayer Γ u F j)
    (hb : Frozen Γ base)
    (init : ∀ y, FlagRows (u y) rev (j y) (base y) 0 (Γ.mem y)) :
    Work Γ (fun y => rowFee F (u y) rev (j y)) (fun y w =>
      Above (base y) (Γ.mem y) w ∧
      FlagRows (u y) rev (j y) (base y) (sectionProgram (u y)).length w) := by
  let I y n w := Above (base y) (Γ.mem y) w ∧ FlagRows (u y) rev (j y) (base y) n w
  refine Work.walk (I:=I) (U:=fun y => allowanceAt F (u y) rev (j y)) L.length.num
    (fun y => ⟨⟨0,Keeps.refl _ _ _⟩,init y⟩) ?_
  intro Y Δ f t i hi bound H
  have A := nextTrail (u:=fun y => u (f y)) (j:=fun y => j (f y)) (rev:=rev)
    (L.live.trans t) (hb.scope t) hi (fun y => (H y).2)
  refine ((L.scope t).advance hi bound A).post ?_
  intro y w hw
  exact ⟨(H y).1.trans (flagRow_above hw.1),(H y).2.next hw⟩

end WideJob
end

end BSV2.RAM.Main.Job
