import BSV2.GridRunSampleTypes
import BSV2.LunaReachGridPositions

/-! Separation of the refreshed record from the rest of the scan. Unmodified records retain the same address numbering. -/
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

variable {z : WideJob p d b} {v : Request} {q : X → Request}
  {c s i : ℕ} {m w : Mem}

structure Admissible (c : ℕ) (z : WideJob p d b) (v : Request) : Prop where
  start : baseAt z ≤ v.origin
  room : v.origin ≤ (z.val.n+2)^c
  tick : v.ref < clockAt z
  length : v.groups ≤ (z.val.n+2)^c
  pos : 0<v.width
  block : v.band < axes z/v.width

theorem Above.count (h : Above v.origin m w) (ok : Admissible c z v) :
    w (countAt z)=m (countAt z) := h.read ok.start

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

def Commit (mark target len : ℕ) (m w : Mem) :=
  ∃ v, Above mark m v ∧ Keeps target len v w

theorem Commit.read {a t l j : ℕ} {m w : Mem} (q : Commit a t l m w) (ha : j<a)
    (ht : j<t ∨ t+l≤j) : w j=m j := by
  obtain ⟨_,e,h⟩ := q
  exact (h _ ht).trans (e.read ha)

theorem Commit.stay {a t l : ℕ} {m w : Mem} (q : Commit a t l m w) (ht : t≤a) :
    Above t m w := by
  obtain ⟨_,⟨_,e⟩,h⟩ := q
  exact (Above.of_keeps e ht).trans ⟨l,h⟩

theorem Span.other (a : Span c z v s) (hk : Commit v.origin (startAt z v s i)
    (volume z v) m w) {j : Fin (samples z v)} (hne : j.val≠i)
    {D : Lot z v} (hd : Groups (code z) m (startAt z v s j.val) D) :
    Groups (code z) w (startAt z v s j.val) D := by
  apply hd.retain
  intro r hr hu
  have hu' : r<startAt z v s j.val+volume z v := hu
  refine hk.read (hu'.trans_le (a.endAt j.isLt)) ?_
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inl (hu'.trans_le (next_record h))
  exact .inr ((next_record h).trans hr)

structure Through (z : WideJob p d b) (v : Request) (s : ℕ) (D : Series z v)
    (initial : Mem) (i : ℕ) (m : Mem) : Prop where
  stable : Above s initial m
  done : ∀ j : Fin (samples z v), j.val < i →
    Groups (code z) m (startAt z v s j.val) (answers z v D j)
  left : ∀ j : Fin (samples z v), i ≤ j.val →
    Groups (code z) m (startAt z v s j.val) (D j)

variable {D : Series z v} {m₀ : Mem}

theorem Through.next (a : Span c z v s) (hi : i<samples z v)
    (r : Through z v s D m₀ i m)
    (hk : Commit v.origin (startAt z v s i) (volume z v) m w)
    (hr : Groups (code z) w (startAt z v s i) (answers z v D ⟨i,hi⟩)) :
    Through z v s D m₀ (i+1) w := by
  have hs := hk.stay ((Nat.le_add_right ..).trans (a.endAt hi))
  obtain ⟨l,h⟩ := hs
  refine ⟨r.stable.trans (.of_keeps h (Nat.le_add_right ..)),?_,?_⟩
  · intro j hj
    by_cases e : j.val=i
    · rw [show j=⟨i,hi⟩ from Fin.ext e]
      exact hr
    exact a.other hk (j:=j) e (r.done j (by omega))
  intro j hj
  exact a.other hk (j:=j) (by omega) (r.left j (by omega))

end WideJob
end

end BSV2.RAM.GridRun.Job
