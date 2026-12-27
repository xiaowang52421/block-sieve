import BSV2.RAMTourRun
import BSV2.LunaSpaceBase
import BSV2.LunaSelectSigns

/-! The sign sweeps use identical register and workspace bounds. Allow a single polynomial reserve for all indices. -/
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

theorem TourSpace.place {r : ℕ}
    (cap : Capacity F (max r 32+1) h z) (ha : baseAt z ≤ a) (hc : a ≤ (z.val.n+2)^r)
    (ho : v.origin = a + (z.val.n+2)^32) (ht : v.ref < clockAt z)
    (hb : 0 < β) (hs : β ≤ H z.val.n) : TourSpace F (max r 32+1) h z v β a := by
  refine ⟨ha,hb,hs,cap,?_⟩
  intro i hi
  exact luna_fits_pass (dispatch_valid v hi) rfl ha hc ho ht

theorem TourSpace.sign (P : TourSpace F c h z v β a) (neg : Bool) :
    TourSpace F c h z {v with neg:=neg} β a := by
  refine ⟨P.start,P.pos,P.bound,P.cap,?_⟩
  intro i hi
  have r := P.room i hi
  exact ⟨r.start,r.space,r.cap,r.tick,r.groups,r.limit⟩

theorem Express.sign (E : Express Γ q) (neg : Bool) :
    Express Γ (fun y => {q y with neg:=neg}) :=
  ⟨E.origin,E.lo,E.hi,E.ref,E.groups,E.width,E.band,.const neg.toNat,E.adj,E.rev⟩

def Tour.sign (T : Tour Γ u q s loc src dst F c h) (neg : Bool) :
    Tour Γ u (fun y => {q y with neg:=neg}) s loc src dst F c h :=
  ⟨T.live,T.req.sign neg,T.beta,T.address,T.input,T.output,T.source,T.target,
    fun y => (T.space y).sign neg⟩

end WideJob
end

end BSV2.RAM.Main.Job
