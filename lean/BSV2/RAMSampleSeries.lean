import BSV2.RAMSampleOne

/-! Disjoint in-place records for distinct coded evaluations. Each record
contains the entire input to one interval scan. -/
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

variable {q : X → Request} {z : WideJob p d b} {v : Request}
  {s i : ℕ} {m w : Mem}

def Request.atBand (v : Request) (j : ℕ) := {v with band:=j}
def samples (z : WideJob p d b) (v : Request) := axes z/v.width
abbrev Series (z : WideJob p d b) (v : Request) := Fin (samples z v) → Lot z v
def startAt (z : WideJob p d b) (v : Request) (s j : ℕ) := s+j*volume z v

theorem Express.atBand {i : X → ℕ} (h : Express Γ q) (hi : Frozen Γ i) :
    Express Γ (fun y => (q y).atBand (i y)) :=
  ⟨h.origin,h.lo,h.hi,h.ref,h.groups,h.width,hi,h.neg,h.adj,h.rev⟩

structure Span (c : ℕ) (z : WideJob p d b) (v : Request) (s : ℕ) : Prop where
  start : baseAt z≤s
  room : s + samples z v*volume z v ≤ v.origin
  top : v.origin ≤ (z.val.n+2)^c
  tick : v.ref < clockAt z
  length : v.groups ≤ (z.val.n+2)^c
  pos : 0<v.width

theorem Span.endAt (a : Span c z v s) (hi : i<samples z v) :
    startAt z v s i + volume z v ≤ v.origin := by
  have h := Nat.mul_le_mul_right (volume z v) hi
  rw [Nat.succ_mul] at h
  exact (Nat.add_assoc ..).le.trans ((Nat.add_le_add_left h s).trans a.room)

theorem Span.ok (a : Span c z v s) (hi : i<samples z v) :
    Admissible c z (v.atBand i) :=
  ⟨a.start.trans ((Nat.le_add_right ..).trans a.room),a.top,a.tick,a.length,a.pos,hi⟩

theorem next_record {j : ℕ} (h : i<j) :
    startAt z v s i + volume z v ≤ startAt z v s j := by
  have q := Nat.mul_le_mul_right (volume z v) h
  rw [Nat.succ_mul] at q
  exact (Nat.add_assoc ..).le.trans (Nat.add_le_add_left q s)

def Stack (z : WideJob p d b) (v : Request) (s : ℕ) (D : Series z v) (m : Mem) :=
  ∀ i, Groups (code z) m (startAt z v s i.val) (D i)

end WideJob
end

end BSV2.RAM.Main.Job
