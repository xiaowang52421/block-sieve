import BSV2.LunaSectionGridPlateEffect
import BSV2.LunaSectionGridSheetSupport

/-! Dyadic partition of the signed exceptional addresses. -/
namespace BSV2.RAM.GridRun.Job.WideJob
variable {p d : ℕ} {b : Family p d}

theorem axes_pow (z : WideJob p d b) : ∃ q : ℕ, axes z = 2^q := z.val.size.pad

end BSV2.RAM.GridRun.Job.WideJob

namespace BSV2.Coding
open Finset SparseCount
variable {G H ell β e : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]

theorem sum_pick_assigned_grid {R : Type} [CommRing R]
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