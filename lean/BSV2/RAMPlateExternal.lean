import BSV2.RAMPlateStore

/-! Run a scale against ordinary physical input and accumulate its entire contribution in ordinary physical output. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D A₀ : ∀ y, Plate (u y)}
  {Z : ∀ y, BundleInput (u y) (q y) (s y)}

theorem accumulate (F : Provider (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hf : ∀ y, FitsTray (u y) (q y) (s y))
    (hx : Frozen Γ src) (hd : Frozen Γ dst)
    (hi : ∀ y, src y + extent (u y) ≤ loc y)
    (ho : ∀ y, dst y + extent (u y) ≤ loc y)
    (input : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (old : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y)
        (A₀ y + portion (u y) (q y) adj (targets (u y) (q y) (s y) (l y)) (D y))) := by
  refine (H.load_plate F h hx hi input).chain ?_
  intro Y Δ f p M
  let K := H.advance p (fun y => (M y).1)
  refine (K.run (D:=fun y => stretch (s (f y)) (q (f y)) (D (f y)))
    F h adj (fun _ => hc _) (fun y => (M y).2)).chain ?_
  intro Z Θ g r R
  let L := K.advance r (fun z => (R z).1)
  have stable z := (Above.trans (M (g z)).1 (R z).1).lower (tray_after ..)
  refine (L.store_plate (D:=fun z => D (f (g z))) (A₀:=fun z => A₀ (f (g z)))
    F h adj (fun _ => hf _) (hd.scope (p.trans r)) (fun _ => ho _)
    (fun z => hold (old _) (stable z) (ho _)) (fun z => (R z).2)).post ?_
  exact fun z _ hw => ⟨⟨_,stable z,hw.1⟩,hw.2⟩

end Pass

end WideJob
end

end BSV2.RAM.Main.Job
