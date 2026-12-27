import BSV2.GridRunCompile
import BSV2.RAMBatchCopy

/-! Stage the packed input, execute a sampled transform and return only its assigned interval. -/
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
section
variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]

theorem stage (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + volume (u y) (q y)) (fun y w =>
      Above (q y).origin (Γ.mem y) w ∧ Records c (u y) (q y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (D y)) := by
  refine (compile_request (u:=u) h t e ok).seq (S:=fun y => volume (u y) (q y)) ?_
  intro Y Δ g v hw
  let f y := u (g y)
  have keep y : Above (q (g y)).origin (Γ.mem (g y)) (Δ.mem y) := by
    obtain ⟨_,hk⟩ := (hw y).1
    exact Above.of_keeps hk ((q _).order c _).1
  have q₀ := Work.copy_groups (C:=fun y => code (f y)) (D:=fun y => D (g y))
    (hs.scope v) ((e.data (u:=u) c t).scope v) (e.groups v)
    (point_count (u:=f) (t.trans v)) (order_fast (u:=f) (t.trans v)) ((t.trans v).wide (bitSpace b _))
    (fun y => (hd (g y)).retain fun _ _ he => (keep y).read (he.trans_le (bound _)))
    (fun y => .inl ((bound (g y)).trans
      (((q (g y)).order c _).1.trans ((q (g y)).order c _).2)))
  refine q₀.post ?_
  intro y w hv
  have a := (q (g y)).order c (f y).val.n
  exact ⟨(keep y).trans (.of_keeps hv.1 (a.1.trans a.2)),
    (hw y).2.preserve (ok _) (qc _) hv.1,hv.2⟩

end

section
variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]

def expense (op : Slice.Mode) (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b)
    (v : Request) :=
  (z.val.cold h+volume z v)+charge op F h z v

theorem invoke [Fact p.Prime] (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y)) :
    Work Γ (fun y => expense op F h (u y) (q y)) (fun y w =>
      Above (q y).origin (Γ.mem y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (response op (u y) (q y) (D y))) := by
  refine (stage (u:=u) (D:=D) t e ok qc hs bound hd).seq
    (S:=fun y => charge op F h (u y) (q y)) ?_
  intro Y Δ f r hw
  have k := run (u:=fun y => u (f y)) op (t.trans r) (e.scope r)
    (fun y => ok (f y)) (fun y => qc (f y))
    (fun y => (hw y).2.1)
    (fun y => D (f y)) (fun y => (hw y).2.2)
  exact k.post fun y _ hv => ⟨(hw y).1.trans ⟨_,hv.1⟩,hv.2⟩

end

section
variable {q : X → Request} {D : ∀ y, Lot (u y) (q y)} {s : X → ℕ} [Fact (1<p^(d+1))]
variable {out : X → ℕ}

theorem commit [Fact p.Prime] (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y))
    (hs : Frozen Γ s) (bound : ∀ y, s y+volume (u y) (q y)≤(q y).origin)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (s y) (D y))
    (ho : Frozen Γ out) (endOut : ∀ y, out y+volume (u y) (q y)≤(q y).origin) :
    Work Γ (fun y => expense op F h (u y) (q y)+volume (u y) (q y)) (fun y w =>
      Commit (q y).origin (out y) (volume (u y) (q y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (out y) (response op (u y) (q y) (D y))) := by
  refine (invoke (u:=u) (D:=D) op t e ok qc hs bound hd).seq
    (S:=fun y => volume (u y) (q y)) ?_
  intro Y Δ f r hw
  let z y := u (f y)
  have H := Work.copy_groups (C:=fun y => code (z y))
    (D:=fun y => response op (z y) (q (f y)) (D (f y)))
    ((e.data (u:=u) c t).scope r) (ho.scope r) (e.groups r)
    (point_count (u:=z) (t.trans r)) (order_fast (u:=z) (t.trans r))
    ((t.trans r).wide (bitSpace b _)) (fun y => (hw y).2)
    (fun y => .inr ((endOut (f y)).trans
      (((q (f y)).order c _).1.trans ((q (f y)).order c _).2)))
  exact H.post fun y _ hv => ⟨⟨_,(hw y).1,hv.1⟩,hv.2⟩

end

end WideJob
end

end BSV2.RAM.GridRun.Job
