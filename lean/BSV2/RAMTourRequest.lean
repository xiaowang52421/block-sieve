import BSV2.RAMTourCommit
import BSV2.LunaScaleWeights

/-! Obtain the physical group count and dyadic width from the actual multiplicity and the loop index. -/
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

def dispatch (z : WideJob p d b) (v : Request) (β i : ℕ) : Request :=
  {v with groups := groupCount z (SparseCount.need (ell z.val.n) β (2^i)), width := 2^i}

omit [Fact (1<p^(d+1))]

theorem dispatch_valid (v : Request) (hi : i ∈ validScales (axes z) (ell z.val.n) β) :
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
    (h : ∀ x, i x ∈ validScales (m x) (l x) (β x)) :
    Frozen Γ (fun x => SparseCount.need (l x) (β x) (2^(i x))) := by
  intro Y Δ f t
  refine (k t).congr ?_
  intro y
  exact ite_eq_left (h (f y))

end WideJob
end

end BSV2.RAM.Main.Job
