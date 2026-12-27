import BSV2.RAMEmitAnswer

/-! A uniform calculation on decoded candidates compiles into the executable enumeration interface across all live extensions. -/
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

def Resolves (u : X → WideJob p d b) (P : ∀ i, AxisPlan (u i)) (M : ∀ i, MapAt (u i))
    (r s : X → ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Ξ : Scope Y⦄ ⦃f : Y → X⦄
    ⦃a : ∀ i, Fin (points (u (f i)))⦄ ⦃w : ∀ i, Fin (moveCount (u (f i)) (s (f i)))⦄,
    Query Ξ (fun i => u (f i)) (fun i => r (f i)) (fun i => s (f i)) a w →
    Answer Ξ (fun i => u (f i)) (fun i => P (f i)) (fun i => M (f i)) (fun i => s (f i)) a w

theorem Phase.enumerate (L : Phase Γ u r s) (A : Resolves u P M r s) :
    Enumeration Γ u P M s := by
  refine ⟨L.count,?_,?_,?_⟩
  · intro Y Δ f t a w ha hw
    refine Generated.of_calc (L.live.trans t) ?_
    intro Z Θ g v loc hl
    have q := (L.scope (t.trans v)).query (a:=fun i => a (g i)) (w:=fun i => w (g i))
      hl.wide (ha.scope v) (hw.scope v)
    exact (A (f:=f ∘ g) q).test
  · intro Y Δ f t a w ha hw ok
    refine Generated.of_calc (L.live.trans t) ?_
    intro Z Θ g v loc hl
    have q := (L.scope (t.trans v)).query (a:=fun i => a (g i)) (w:=fun i => w (g i))
      hl.wide (ha.scope v) (hw.scope v)
    exact (A (f:=f ∘ g) q).dest (fun i => ok (g i))
  intro Y Δ f t a w ha hw ok Z Θ g v j k hj hk
  refine Generated.of_calc ((L.live.trans t).trans v) ?_
  intro W Λ h l loc hl
  let V := (warm p d b).view (((L.live.trans t).trans v).trans l)
  have q := (L.scope (t.trans (v.trans l))).query (a:=fun i => a (g (h i)))
    (w:=fun i => w (g (h i))) hl.wide (ha.scope (v.trans l)) (hw.scope (v.trans l))
  exact (A (f:=f ∘ g ∘ h) q).matrix (fun i => ok (g (h i)))
    (fun i => j (h i)) (fun i => k (h i)) (V.read hl.wide (hj.scope l)).calc
    (V.read hl.wide (hk.scope l)).calc

end WideJob
end

end BSV2.RAM.Main.Job
