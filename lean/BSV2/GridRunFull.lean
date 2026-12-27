import BSV2.GridRunBatch
import BSV2.LunaSelectGridTail

/-! Use the same command for a full interval in the dense branch. Padding gives at least one axis even for the scalar case. -/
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

variable {z : WideJob p d b} {rev : Bool} {addr src dst : X → ℕ}
variable {D : ∀ y, Plate (u y)} {F : Kernel (p^(d+1))} {c h : ℕ}

def entireRequest (z : WideJob p d b) (rev : Bool) (a : ℕ) : Request :=
  ⟨a,0,2*clockAt z,0,z.val.packs,axes z,0,false,false,rev⟩

theorem express_entire (t : Live (frame p d b) Γ (fun y => (u y).val))
    (rev : Bool) (ha : Frozen Γ addr) :
    Express Γ (fun y => entireRequest (u y) rev (addr y)) :=
  ⟨ha,.const 0,(Frozen.const 2).mul ((clock_frozen b).scope t),.const 0,
    (shape b).lines.scope t,(axes_frozen b).scope t,.const 0,.const 0,.const 0,.const rev.toNat⟩

theorem axes_pos (z : WideJob p d b) : 0 < axes z := by
  obtain ⟨j,hj⟩ := z.val.size.pad
  change 0 < z.val.P.G
  rw [hj]
  exact Nat.pow_pos (by decide)

theorem entire_ok (z : WideJob p d b) {a : ℕ} (ha : baseAt z ≤ a) (rev : Bool)
    (ht : a ≤ (z.val.n+2)^c) (hk : z.val.packs ≤ (z.val.n+2)^c) :
    Admissible c z (entireRequest z rev a) :=
  ⟨ha,ht,z.val.size.nonempty,hk,axes_pos z,
    show 0 < axes z / axes z by rw [Nat.div_self (axes_pos z)]; decide⟩

def fullImage (z : WideJob p d b) (rev : Bool) (D : Plate z) :=
  matrixPlate z (intervalAction z rev 0 (2*clockAt z)) D

theorem full_response (z : WideJob p d b) (rev : Bool) (a : ℕ) (D : Plate z) :
    response (.dense false) z (entireRequest z rev a) D = fullImage z rev D := by
  unfold response entireRequest
  rw [Slice.Mode.all_result]
  rfl

def fullCost (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) :=
  2*z.val.cold h + 2*extent z + z.val.packs *
    SparseCount.denseCap (rankAt z) (ell z.val.n) (chargeExponent b) (F.alpha z.val.n)
      (points z) (axes z)

theorem entire_cost (F : Kernel (p^(d+1))) (h : ℕ) (z : WideJob p d b) (rev : Bool) (a : ℕ) :
    expense (.dense false) F h z (entireRequest z rev a) + volume z (entireRequest z rev a)
      = fullCost F h z := by
  simp only [expense,charge,volume,Slice.Mode.transform,entireRequest,axes,Slice.axes_all,
    Finset.card_univ,Fintype.card_fin,fullCost,extent]
  ring

theorem dense [Fact p.Prime] [Fact (1<p^(d+1))] (t : Live (frame p d b) Γ (fun y => (u y).val))
    (qc : ∀ y, Capacity F c h (u y)) (ha : Frozen Γ addr)
    (ok : ∀ y, Admissible c (u y) (entireRequest (u y) rev (addr y)))
    (hs : Frozen Γ src) (bound : ∀ y, src y + extent (u y) ≤ addr y)
    (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (ho : Frozen Γ dst) (last : ∀ y, dst y + extent (u y) ≤ addr y) :
    Work Γ (fun y => fullCost F h (u y)) (fun y w =>
      Commit (addr y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (fullImage (u y) rev (D y))) := by
  have k := commit (u:=u) (q:=fun y => entireRequest (u y) rev (addr y)) (D:=D)
    (.dense false) t (express_entire (u:=u) t rev ha) ok qc hs bound hd ho last
  exact (k.mono (fun y => (entire_cost F h (u y) rev (addr y)).le)).post
    fun y _ hv => ⟨hv.1,by rw [← full_response (u y) rev (addr y)]; exact hv.2⟩

end WideJob
end

end BSV2.RAM.GridRun.Job
