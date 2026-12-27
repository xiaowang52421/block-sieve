import BSV2.RAMSampleSeries

/-! An in-place scan overwrites only its own record. Earlier results and
all the later input batches retain their full mathematical meanings. -/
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

variable [Fact (1<p^(d+1))]

def answers (z : WideJob p d b) (v : Request) (D : Series z v) : Series z v :=
  fun j => response .scan z (v.atBand j.val) (D j)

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

end BSV2.RAM.Main.Job
