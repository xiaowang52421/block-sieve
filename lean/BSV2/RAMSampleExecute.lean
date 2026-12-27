import BSV2.RAMSampleTable
import BSV2.AppendixScaleFactorySliceAdjoint

/-! One charged call on a genuinely varying batch and interval. The adjoint
flag chooses projection before or after the appropriate tensor product. -/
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

abbrev Lot (z : WideJob p d b) (v : Request) :=
  Slice.Batch ((engine p d b).grid z) (p^(d+1)) (rankAt z) v.groups z.val.lanes

variable {q : X → Request} {z : WideJob p d b} {v : Request} {m w : Mem}
  [Fact (1<p^(d+1))]

def scores (z : WideJob p d b) (v : Request) :=
  weights ((engine p d b).reference z v.ref) v.neg

def response (op : Slice.Mode) (z : WideJob p d b) (v : Request) (D : Lot z v) : Lot z v :=
  op.apply (ambient z) (sectionMatrix z v) (scores z v) (chunk (axes z) v.width v.band)
    (ell z.val.n) v.adj v.rev D

def charge (op : Slice.Mode) (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b)
    (v : Request) :=
  op.budget F z.val.n z.val.S (rankAt z) 4 h v.groups (scores z v) v.width v.band

theorem request_run (op : Slice.Mode) (qc : Capacity F c h z) (a : Admissible c z v)
    (hr : Records c z v m) (D : Lot z v) (hd : Groups (code z) m (v.data c z.val.n) D) :
    op.Performs F (Supply.base p) c (Slice.degree F c) (params z v)
      m (charge op F h z v) (fun w => Keeps v.origin ((z.val.n+2)^(c+5)) m w ∧
        Groups (code z) w (v.data c z.val.n) (response op z v D)) := by
  let : NeZero z.val.lanes := ⟨(shape.pos z.val).ne'⟩
  have e := op.placed (L:=z.val.lanes) (M:=sectionMatrix z v) v.neg v.adj v.rev qc.ready
    (show c+6≤Slice.degree F c from le_max_right ..) a.room a.length le_rfl
    (radix_choice p) (radix_unit d hp.out) a.pos a.block hr (section_eval z v) D hd
  exact Slice.Mode.Performs.post op e fun _ h => ⟨h.1,h.2.2.2⟩

theorem run (op : Slice.Mode) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Admissible c (u y) (q y))
    (qc : ∀ y, Capacity F c h (u y)) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y))
    (hr : ∀ y, Records c (u y) (q y) (Γ.mem y))
    (D : ∀ y, Lot (u y) (q y)) (hd : ∀ y, Groups (code (u y)) (Γ.mem y) ((q y).data c (u y).val.n) (D y)) :
    Work Γ (fun y => charge op F h (u y) (q y)) (fun y w =>
      Keeps (q y).origin (((u y).val.n+2)^(c+5)) (Γ.mem y) w ∧
      Groups (code (u y)) w ((q y).data c (u y).val.n) (response op (u y) (q y) (D y))) :=
  op.work (express_call (u:=u) t e g) fun y =>
    request_run op (qc y) (ok y) (hr y) (D y) (hd y)

end WideJob
end

end BSV2.RAM.Main.Job
