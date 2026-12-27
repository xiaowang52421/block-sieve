import BSV2.RAMWarmPositions

/-! Calculate the number of grouped axes once and leave it below all bank
and data writes. The subsequent caller reads it in constant time. -/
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

def axes (z : WideJob p d b) := Axis.count (((settings (p:=p) (d:=d) (b:=b)).design 0 z).moduliList.length)

theorem axes_le (z : WideJob p d b) : axes z ≤ 2*H z.val.n := by
  let D := (settings (p:=p) (d:=d) (b:=b)).design 0 z
  exact D.count_le z.val.ok.resolution.2.1 (D.length_ge z.val.ok.smooth z.property)

theorem count_run (t : Live (frame p d b) Γ (fun y => (u y).val)) :
    ∃ k, Work Γ (fun y => limit (u y).val.n^k)
      (fun y w => Keeps (countAt (u y)) (limit (u y).val.n^k) (Γ.mem y) w ∧
        w (countAt (u y)) = axes (u y)) := by
  let L := (warm p d b).view t
  have q := cell t
  have e := liftTo (u:=u) t q.wide
  exact L.execute q (Strip.one ((engine p d b).atlas.count.scope e)).output

theorem count_read (t : Live (frame p d b) Γ (fun y => (u y).val))
    (h : ∀ y, Γ.mem y (countAt (u y)) = axes (u y)) :
    Quick Γ (fun y => axes (u y)) :=
  (cell t).read h (((Bound.const 2).mul (shape.height t).wide).mono fun y => axes_le (u y))

theorem scale_reg : Frozen (frame p d b) (fun x => ell x.n) :=
  .reg 7 (size.mono fun x => (Gen.Case.ell_le _).trans (x.toCase.pad_le.trans x.size_le))
    (fun _ => rfl)

theorem smooth_reg : Frozen (frame p d b) (fun x => x.L) :=
  .reg 47 (size.mono fun x => x.toCase.L_le.trans (x.toCase.pad_le.trans x.size_le))
    (fun _ => rfl)

end WideJob
end

end BSV2.RAM.Main.Job
