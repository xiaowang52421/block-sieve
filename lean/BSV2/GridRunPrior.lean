import BSV2.LunaReachGridInstall
import BSV2.GridRunSpans

/-! The direction tables and the axis count are below every working region. -/
namespace BSV2.RAM.GridRun.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Finset
variable {p d : ℕ} {b : Family p d} {x : Job p d b}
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

variable {z : WideJob p d b} {a : ℕ} {m w : Mem}

structure Prior (z : WideJob p d b) (m : Mem) : Prop where
  paths : Directions m (tableAt z) (chart z)
  count : m (countAt z)=axes z

theorem Prior.advance (h : Prior z m) (g : Above a m w) (ha : baseAt z≤a) : Prior z w := by
  obtain ⟨k,hk⟩ := g
  exact ⟨directions_left h.paths hk ((Nat.le_succ _).trans ha),
    (hk _ (.inl ha)).trans h.count⟩


theorem Above.lower {a t : ℕ} (p : Above t m w) (h : a≤t) : Above a m w := by
  obtain ⟨_,hk⟩ := p
  exact .of_keeps hk h

end WideJob
end

end BSV2.RAM.GridRun.Job
