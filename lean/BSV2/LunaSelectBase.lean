import BSV2.RAMPlateEffect
import BSV2.RAMSheetSupport

/-! The dyadic scale partition of a signed exceptional set. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
  {f : X → Job p d b} {g : Y → X}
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
variable [Fact (1<p^(d+1))]

omit [Fact (1<p^(d+1))] in
theorem axes_pow (z : WideJob p d b) : ∃ q : ℕ, axes z = 2^q := by
  exact ⟨_, rfl⟩

end WideJob
end
end BSV2.RAM.Main.Job

namespace BSV2.Coding
open Finset SparseCount
variable {G H ell β e : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem sum_pick_assigned {R : Type} [CommRing R]
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (he : 1 ≤ ell) (hb : 0 < β)
    (hh : H < 2^ell) (hg : G ≤ 2*H) (hpow : ∃ q : ℕ, G = 2^q)
    (hr : 2^root G ell β ≤ G) (x : Cell I e → R) :
    (∑ i ∈ validScales G ell β, Row.pick (strip e (assigned w ell β i)) x) =
      Row.pick (strip e (above w univ β)) x := by
  funext o
  have hs := assigned_sum w hw he hb hh hg hpow hr
    (fun y => if y = o.1 then x o else 0)
  simpa only [Finset.sum_apply, Row.pick, strip_mem, Finset.sum_ite_eq',
    Finset.sum_ite_eq] using hs

end BSV2.Coding

