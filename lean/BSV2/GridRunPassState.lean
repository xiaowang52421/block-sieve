import BSV2.GridRunPassSpace
import BSV2.GridRunPassFee
import BSV2.LunaMovesGridHeaderKeep
import BSV2.LunaMovesGridSizes

/-! The interpolation bank, the row tickets and the frozen bounds survive every scan and every change of live frame. -/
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

variable {F : Kernel (p^(d+1))} {c h : ℕ}
variable [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}

structure InPlace (e : AtScale z v β i) (a : ℕ) (m : Mem) : Prop extends Prior z m where
  bank : preparedAt z v (bankAt a) m
  sheet : e.Stored (sheetAt z v a) m

theorem InPlace.advance {e : AtScale z v β i} (h : InPlace e a m)
    (g : Above (trayAt z v β a) m w) (ha : baseAt z≤a) : InPlace e a w := by
  refine ⟨h.toPrior.advance g (ha.trans (tray_after ..)),prep_retain h.bank g (Nat.le_add_right ..),?_⟩
  obtain ⟨_,hk⟩ := g
  exact h.sheet.retain hk le_rfl

structure Pass (Γ : Frame X) (u : X → WideJob p d b) (q : X → Request)
    (s l loc : X → ℕ) (e : ∀ x, AtScale (u x) (q x) (s x) (l x)) (c : ℕ) where
  live : Live (frame p d b) Γ (fun y => (u y).val)
  req : Express Γ q
  dims : Sizes Γ u q s
  low : Frozen Γ loc
  room : ∀ y, FitsPass c (u y) (q y) (s y) (loc y)
  data : ∀ y, InPlace (e y) (loc y) (Γ.mem y)

def Pass.advance (H : Pass Γ u q s l loc e c) (t : Live Γ Δ g)
    (r : ∀ y, Above (trayAt (u (g y)) (q (g y)) (s (g y)) (loc (g y))) (Γ.mem (g y)) (Δ.mem y)) :
    Pass Δ (fun y => u (g y)) (fun y => q (g y)) (fun y => s (g y))
      (fun y => l (g y)) (fun y => loc (g y)) (fun y => e (g y)) c :=
  ⟨H.live.trans t,H.req.scope t,H.dims.scope t,H.low.scope t,fun _ => H.room _,
    fun y => (H.data _).advance (r y) (H.room _).start⟩

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H

theorem bank : Frozen Γ (fun y => bankAt (loc y)) :=
  ((H.low.add (.const 1)).add (.const 1)).add (.const 1)

theorem sheet : Frozen Γ (fun y => sheetAt (u y) (q y) (loc y)) := H.dims.fast_end H.bank

theorem tray : Frozen Γ (fun y => trayAt (u y) (q y) (s y) (loc y)) :=
  H.sheet.add (((shape b).cols.scope H.live).mul H.dims.span)

theorem stack : Frozen Γ (fun y => stackAt (u y) (q y) (s y) (loc y)) :=
  H.tray.add ((H.dims.rows.mul H.req.groups).mul
    ((point_count (u:=u) H.live).mul (order_fast (u:=u) H.live)))

theorem tracks (d' : Bool) :
    Express Γ (fun y => { (q y).expand (aux (u y) (q y)) with adj:=d' }) :=
  ⟨H.req.origin,H.req.lo,H.req.hi,H.req.ref,H.dims.rank.mul H.req.groups,
    H.req.width,H.req.band,H.req.neg,.const d'.toNat,H.req.rev⟩

end Pass

def Loaded (z : WideJob p d b) (v : Request) (β a : ℕ) (D : BundleInput z v β) (m : Mem) :=
  Tray z v (trayAt z v β a) D m

def Scanning (z : WideJob p d b) (v : Request) (β a : ℕ) (D : Expanded z v) (m : Mem) :=
  Stack z (v.expand (aux z v)) (stackAt z v β a) D m

def Progressing (z : WideJob p d b) (v : Request) (β a : ℕ) :=
  Above (trayAt z v β a)

namespace Pass
variable (H : Pass Γ u q s l loc e c)
include H
variable {D : ∀ y, BundleInput (u y) (q y) (s y)} {Y₀ : ∀ y, Expanded (u y) (q y)}

theorem scan [Fact (1<p^(d+1))] (F : Kernel (p^(d+1))) (h : ℕ) (adj : Bool)
    (hc : ∀ y, Capacity F c h (u y))
    (hd : ∀ y, Scanning (u y) (q y) (s y) (loc y) (Y₀ y) (Γ.mem y)) :
    Work Γ (fun y => passFee F h (u y) (q y)) (fun y w =>
      Progressing (u y) (q y) (s y) (loc y) (Γ.mem y) w ∧
      Scanning (u y) (q y) (s y) (loc y) (sweepOn (u y) (q y) adj (Y₀ y)) w) := by
  refine use_within (A:=2) ((series_run (u:=u)
    (q:=fun y => {(q y).expand (aux (u y) (q y)) with adj:=adj}) (D:=Y₀)
    H.live (H.tracks adj) (fun y => (H.room y).scans (e y) adj) hc
    H.stack hd).post ?_) (fun y => within_scan F h _ _ adj)
  exact fun y _ hw => ⟨hw.1.lower (stack_after ..),hw.2⟩

end Pass

end WideJob
end

end BSV2.RAM.GridRun.Job
