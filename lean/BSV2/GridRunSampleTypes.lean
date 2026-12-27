import BSV2.GridRunAccess
import BSV2.GenCodeBasis
import BSV2.LunaSelectGridTail

/-! Sample records for a visible grid. The same batch of groups supplies every band in a scan. -/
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

def Request.atBand (v : Request) (j : ℕ) := {v with band:=j}
def Request.expand (v : Request) (r : ℕ) := {v with groups:=r*v.groups}
def samples (z : WideJob p d b) (v : Request) := axes z/v.width
abbrev Series (z : WideJob p d b) (v : Request) := Fin (samples z v) → Lot z v
def startAt (z : WideJob p d b) (v : Request) (s j : ℕ) := s+j*volume z v
def Stack (z : WideJob p d b) (v : Request) (s : ℕ) (D : Series z v) (m : Mem) :=
  ∀ i, Groups (code z) m (startAt z v s i.val) (D i)

def answers (z : WideJob p d b) (v : Request) (D : Series z v) : Series z v :=
  fun j => response .scan z (v.atBand j.val) (D j)

def aux [Fact p.Prime] (z : WideJob p d b) (v : Request) := Curve.rank p d (samples z v)
def blockCount (z : WideJob p d b) (v : Request) (β : ℕ) :=
  SparseCount.need (ell z.val.n) β v.width

def extent (z : WideJob p d b) := z.val.packs*(points z*rankAt z)
def groupCount (z : WideJob p d b) (k : ℕ) := chunks z.val.P.r (k*z.val.lanes)

def Above (a : ℕ) (m w : Mem) := ∃ l, Keeps a l m w

namespace Above
variable {m w r : Mem} {a s t : ℕ}

theorem of_keeps (h : Keeps s t m w) (e : a≤s) : Above a m w :=
  ⟨s+t,h.subset e (Nat.le_add_left ..)⟩

theorem trans (h : Above a m w) (g : Above a w r) : Above a m r := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,g⟩ := g
  exact ⟨i+j,(h.subset le_rfl (Nat.add_le_add_left (Nat.le_add_right ..) _)).trans
    (g.subset le_rfl (Nat.add_le_add_left (Nat.le_add_left ..) _))⟩

theorem read (h : Above a m w) (e : s<a) : w s=m s := by
  obtain ⟨_,h⟩ := h
  exact h _ (.inl e)

end Above

end WideJob
end

end BSV2.RAM.GridRun.Job
