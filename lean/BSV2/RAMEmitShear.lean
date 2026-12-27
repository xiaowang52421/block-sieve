import BSV2.RAMEmitCompile
import BSV2.LunaMovesEdgeCalc
import BSV2.LunaMovesSectionAct
import BSV2.LunaMovesSectionChoices

/-! Compute the canonical choice and destination for a shear, recovering the same result for any decision instance. -/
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
variable {Ξ : Scope X} [Fact (1<p^(d+1))]

theorem same_choices {G β : ℕ} {I : Fin G → Type}
    {d₁ d₂ : ∀ i, DecidableEq (I i)} {P P' : SparseCount.Layer I}
    {x : SparseCount.Address I} {c : SparseCount.Code G β}
    (h : P = P') :
    c ∈ @choices G I d₁ P β x ↔ c ∈ @choices G I d₂ P' β x := by
  cases Subsingleton.elim d₁ d₂
  cases h
  rfl

set_option maxHeartbeats 750000 in
theorem Query.shear (Q : Query Ξ u r s a w)
    (hs : ∀ i, P i = Tensor.pairPlan (Grid.Clock.pairs ((engine p d b).reference (u i) (r i))))
    (hm : ∀ i, M i = (Tensor.shearStep (Grid.Clock.pairs ((engine p d b).reference (u i) (r i)))
      (ambient (u i))).act) :
    Answer Ξ u P M s a w := by
  let D i := Grid.Clock.pairs ((engine p d b).reference (u i) (r i))
  refine ⟨?_,?_,?_⟩
  · have ht := lunaSectionMove_choices (k:=w) Q.link Q.ref Q.tick Q.decode Q.beta Q.small
      Q.width Q.digit
    refine ht.congr ?_
    intro i
    unfold visits
    exact same_choices ((lunaSectionShear_plan _ _ (Q.tick i)).trans (hs i).symm)
  · intro _
    have hx := lunaSectionMove_point (k:=w) Q.link Q.ref Q.tick Q.decode Q.beta Q.small
      Q.width Q.digit
    refine (Q.encode hx).congr ?_
    intro i
    unfold moved
    rw [lunaSectionShear_plan _ _ (Q.tick i),hs i]
  intro ok j k hj hk
  exact lunaEdgeCalc (u:=u) (P:=P) (M:=M) (Q:=D) (β:=s) (j:=j) (k:=k) (a:=a) (w:=w)
    hs hm ok hj hk

end WideJob
end

end BSV2.RAM.Main.Job
