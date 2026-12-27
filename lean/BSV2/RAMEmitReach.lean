import BSV2.RAMEmitFee
import BSV2.LunaReachSteps

/-! At every actual instruction the next frontier is the advance dictated by its plan. The initial frontier is the original support. -/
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

open SparseCount (Address)

private theorem frontier_map {G : ℕ} {I : Fin G → Type}
    [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {A : Type} (ps : List (SparseCount.Layer I)) (xs : List A)
    (f : A → SparseCount.Layer I) (h : ps = xs.map f)
    (β : ℕ) (S : Finset (Address I)) (i : ℕ) (hi : i < xs.length) :
    Row.prefixReach ps β S (i+1) = Row.advance (f xs[i]) β (Row.prefixReach ps β S i) := by
  subst ps
  rw [Row.prefixReach_succ _ _ _ _ (by simpa using hi), List.getElem_map]

theorem frontier_zero (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    frontier z rev j 0 = startSet z rev j := by
  unfold frontier
  rw [Row.prefixReach]

variable [Fact (1<p^(d+1))]

theorem frontier_next (z : WideJob p d b) (rev : Bool) (j i : ℕ)
    (hi : i < (sectionProgram z).length) :
    frontier z rev j (i+1) =
      Row.advance (sectionStep z i hi).plan (betaJ z j) (frontier z rev j i) :=
  frontier_map (ratePlans z) (sectionProgram z) (fun x => (Tensor.emit (ambient z) x).plan)
    (ratePlans_map_program z) (betaJ z j) (startSet z rev j) i hi

end WideJob
end

end BSV2.RAM.Main.Job
