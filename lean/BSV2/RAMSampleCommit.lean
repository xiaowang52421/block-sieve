import BSV2.RAMSampleRun

/-! Commit a complete response below scratch, allowing equal source and
destination, with an exact interval of lower-memory writes. -/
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

variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]
variable {out : X → ℕ}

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

theorem commit (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y)) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y))
    (ho : Frozen Γ out) (endOut : ∀ y, out y+volume (u y) (q y)≤(q y).origin) :
    Work Γ (fun y => expense op F h (u y) (q y)+volume (u y) (q y)) (fun y w =>
      Commit (q y).origin (out y) (volume (u y) (q y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (out y) (response op (u y) (q y) (D y))) := by
  refine (invoke (u:=u) (D:=D) op t e ok qc g hs bound hd).seq
    (S:=fun y => volume (u y) (q y)) ?_
  intro Y Δ f r hw
  let z y := u (f y)
  have H := Work.copy_groups (C:=fun y => code (z y))
    (D:=fun y => response op (z y) (q (f y)) (D (f y)))
    ((e.data (u:=u) c t).scope r) (ho.scope r) (e.groups r)
    (point_count (u:=z) (t.trans r)) (order_fast (u:=z) (t.trans r))
    ((t.trans r).wide (bitSpace _)) (fun y => (hw y).2)
    (fun y => .inr ((endOut (f y)).trans
      (((q (f y)).order c _).1.trans ((q (f y)).order c _).2)))
  exact H.post fun y _ hv => ⟨⟨_,(hw y).1,hv.1⟩,hv.2⟩

end WideJob
end

end BSV2.RAM.Main.Job
