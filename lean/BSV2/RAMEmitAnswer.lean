import BSV2.RAMEmitPhase

/-! Data required from each actual emitted step for every candidate. Coordinate generation is requested only on accepted codes. -/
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
variable {Ξ : Scope X}

structure Answer (Ξ : Scope X) (u : X → WideJob p d b) (P : ∀ i, AxisPlan (u i))
    (M : ∀ i, MapAt (u i)) (s : X → ℕ) (a : ∀ i, Fin (points (u i)))
    (w : ∀ i, Fin (moveCount (u i) (s i))) : Prop where
  test : Detect Ξ (fun i => visits (u i) (P i) (s i) (a i) (w i))
  dest : (∀ i, visits (u i) (P i) (s i) (a i) (w i)) →
    Calc Ξ (fun i => (code (u i) (moved (u i) (P i) (s i) (a i) (w i))).val)
  matrix : (∀ i, visits (u i) (P i) (s i) (a i) (w i)) →
    ∀ (j k : ∀ i, Fin (rankAt (u i))), Calc Ξ (fun i => (j i).val) →
    Calc Ξ (fun i => (k i).val) →
    Calc Ξ (fun i => (edgeEntry (u i) (P i) (M i) (s i) (a i) (w i) (j i) (k i)).val)

theorem Query.encode (Q : Query Ξ u r s a w) {y : ∀ i, AddressAt (u i)}
    (h : ((engine p d b).atlas.scope Q.link).Point y) :
    Calc Ξ (fun i => (code (u i) (y i)).val) := by
  have hc : Calc (wideEnv p d b) (fun z => z.val.P.N) := settings.period
  exact h.number ((hc.scope Q.link).wide.congr fun i => ((engine p d b).total (u i)).symm)

theorem Query.decode (Q : Query Ξ u r s a w) :
    ((engine p d b).atlas.scope Q.link).Point (fun i => (code (u i)).symm (a i)) :=
  pointDecode Q.link a Q.address

end WideJob
end

end BSV2.RAM.Main.Job
