import BSV2.RAMTourFire

/-! A rejected index has zero contribution. No writable data is needed for this branch. -/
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

theorem step_none (z : WideJob p d b) (v : Request) (β i : ℕ)
    (adj : Bool) (D : Plate z) (h : i ∉ validScales (axes z) (ell z.val.n) β) :
    stepValue z v β adj D i = 0 := ite_eq_right h

omit [Fact (1<p^(d+1))] in
theorem marker_test {m L : X → ℕ}
    (hk : Frozen Γ (fun x => scaleWeight (m x) (L x) (s x) (l x))) :
    Test Γ (fun x => l x ∈ validScales (m x) (L x) (s x)) :=
  ((Quick.const 0).less hk.num).congr fun _ => positive_marker ..

end WideJob
end

end BSV2.RAM.Main.Job
