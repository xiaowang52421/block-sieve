import BSV2.LunaSpaceGridTourCommit
import BSV2.LunaSectionGridPlateLayout
import BSV2.LunaScaleWeights

/-! A requested scale determines its dyadic width and physical group count. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit BSV2.RAM.Gen
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open SparseCount (validScales)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b}
variable {z : WideJob p d b}

def dispatch (z : WideJob p d b) (v : Request) (β i : ℕ) : Request :=
  {v with groups := groupCount z (SparseCount.need (ell z.val.n) β (2^i)), width := 2^i}

theorem dispatch_valid (v : Request) {β i : ℕ}
    (hi : i ∈ validScales (axes z) (ell z.val.n) β) :
    AtScale z (dispatch z v β i) β i := ⟨hi,rfl⟩

theorem dispatch_fit (z : WideJob p d b) (v : Request) (β i : ℕ) :
    FitsTray z (dispatch z v β i) β :=
  pack_bound z (SparseCount.need_pos (ell z.val.n) β (2^i))

theorem group_frozen {r k L : X → ℕ}
    (hr : Frozen Γ r) (hk : Frozen Γ k) (hL : Frozen Γ L)
    (hp : ∀ x, 0<k x) (hl : ∀ x, 0<L x) :
    Frozen Γ (fun x => chunks (r x) (k x * L x)) := by
  intro Y Δ f v
  have hv := (hk.mul hL) v
  exact (((hr v).add hv).sub (.const 1)).quot hv (fun y => Nat.mul_pos (hp _) (hl _))

theorem weight_frozen {m l β i : X → ℕ}
    (k : Frozen Γ (fun x => scaleWeight (m x) (l x) (β x) (i x)))
    (h : ∀ y, i y ∈ validScales (m y) (l y) (β y)) :
    Frozen Γ (fun x => SparseCount.need (l x) (β x) (2^(i x))) := by
  intro Y Δ f t
  refine (k t).congr ?_
  intro y
  exact ite_eq_left (h (f y))

end
end BSV2.RAM.GridRun.Job.WideJob
