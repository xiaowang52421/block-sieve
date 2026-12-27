import BSV2.RAMEdgeEntry

/-! The same bounded code enumeration serves numeric updates and Boolean reachability. -/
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

structure Enumeration (Γ : Frame X) (u : X → WideJob p d b) (P : ∀ i, AxisPlan (u i))
    (M : ∀ i, MapAt (u i)) (s : X → ℕ) : Prop where
  count : Frozen Γ (fun i => moveCount (u i) (s i))
  test : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ y, Fin (points (u (f y)))) (w : ∀ y, Fin (moveCount (u (f y)) (s (f y)))),
    Frozen Δ (fun y => (a y).val) → Frozen Δ (fun y => (w y).val) →
    Generated Δ (fun y => u (f y)) (fun y =>
      Appendix.Gen.bit (visits (u (f y)) (P (f y)) (s (f y)) (a y) (w y)))
  dest : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ y, Fin (points (u (f y)))) (w : ∀ y, Fin (moveCount (u (f y)) (s (f y)))),
    Frozen Δ (fun y => (a y).val) → Frozen Δ (fun y => (w y).val) →
    (∀ y, visits (u (f y)) (P (f y)) (s (f y)) (a y) (w y)) →
    Generated Δ (fun y => u (f y)) (fun y =>
      (code (u (f y)) (moved (u (f y)) (P (f y)) (s (f y)) (a y) (w y))).val)
  matrix : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ (a : ∀ y, Fin (points (u (f y)))) (w : ∀ y, Fin (moveCount (u (f y)) (s (f y)))),
    Frozen Δ (fun y => (a y).val) → Frozen Δ (fun y => (w y).val) →
    (∀ y, visits (u (f y)) (P (f y)) (s (f y)) (a y) (w y)) →
    Entries Δ (fun y => u (f y)) (fun y => M (f y))
      (fun y => (code (u (f y))).symm (a y)) (fun y => moved (u (f y)) (P (f y)) (s (f y)) (a y) (w y))

theorem Enumeration.scope (A : Enumeration Γ u P M s) (v : Live Γ Δ g) :
    Enumeration Δ (fun y => u (g y)) (fun y => P (g y)) (fun y => M (g y)) (fun y => s (g y)) :=
  ⟨A.count.scope v,fun _ _ _ r => A.test (v.trans r),fun _ _ _ r => A.dest (v.trans r),
    fun _ _ _ r => A.matrix (v.trans r)⟩

end WideJob
end

end BSV2.RAM.Main.Job
