import BSV2.RAMEmitParity

/-! Charge a genuine parity branch in the machine. It supplies the correct enumerator on each subdomain. -/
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
variable {P : ∀ y, AxisPlan (u y)} {M : ∀ y, MapAt (u y)}
  {x y : ∀ i, AddressAt (u i)} {S₀ : ∀ y, Finset (AddressAt (u y))}
  {a : ∀ i, Fin (points (u i))} {w : ∀ i, Fin (moveCount (u i) (s i))}
variable {j : X → ℕ} [Fact (1<p^(d+1))]

theorem Round.even (L : Round Γ u j s) (he : ∀ i, j i % 2 = 0) :
    scheduled Γ u j s L.valid := by
  apply L.phase.on_even
  funext i
  have := he i
  omega

theorem Round.odd (L : Round Γ u j s) (he : ∀ i, ¬j i % 2 = 0) :
    scheduled Γ u j s L.valid := by
  apply L.phase.on_odd
  funext i
  have := he i
  omega

theorem Round.dispatch {Q : X → Mem → Prop} (L : Round Γ u j s)
    (go : ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, View Γ Δ f →
      scheduled Δ (fun i => u (f i)) (fun i => j (f i))
        (fun i => s (f i)) (fun i => L.valid (f i)) →
      Scaled Δ (fun i => limit (u (f i)).val.n) (fun i => R (f i)) (fun i => Q (f i))) :
    Scaled Γ (fun i => limit (u i).val.n) R Q := by
  let T i := j i % 2 = 0
  have ht : Test Γ T := (L.step.num.mod (.const 2)).equal (.const 0)
  refine Scaled.branch ht (fun _ => Nat.pow_pos (by decide)) ?_ ?_
  · let v := Γ.restrict (Subtype.val (p:=T))
    exact go v ((L.scope v.live).even fun i => i.property)
  let v := Γ.restrict (Subtype.val (p:=fun i => ¬T i))
  exact go v ((L.scope v.live).odd fun i => i.property)

end WideJob
end

end BSV2.RAM.Main.Job
