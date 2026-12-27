import BSV2.RAMSampleThrough

/-! Loop over all bands of a fixed scale. The scan uses the j-th packed
polynomial value rather than repeating a common input. -/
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
variable [Fact (1<p^(d+1))]

def seriesFee (F : Provider (p^(d+1))) (h : ℕ) (z : WideJob p d b) (v : Request) :=
  ∑ j ∈ range (samples z v), (bill F h z (v.atBand j)+1)

theorem series_run {loc : X → ℕ} {D : ∀ y, Series (u y) (q y)}
    (t : Live (frame p d b) Γ (fun y => (u y).val))
    (e : Express Γ q) (ok : ∀ y, Span c (u y) (q y) (loc y))
    (qc : ∀ y, Capacity F c h (u y)) (g : ∀ y, Γ.mem y (countAt (u y))=axes (u y))
    (hs : Frozen Γ loc) (hd : ∀ y, Stack (u y) (q y) (loc y) (D y) (Γ.mem y)) :
    Work Γ (fun y => seriesFee F h (u y) (q y)) (fun y w =>
      Above (loc y) (Γ.mem y) w ∧ Stack (u y) (q y) (loc y) (answers (u y) (q y) (D y)) w) := by
  let I y := Through (u y) (q y) (loc y) (D y) (Γ.mem y)
  have n : Quick Γ (fun y => samples (u y) (q y)) :=
    (count_read (u:=u) t g).quot e.width.num (fun y => (ok y).pos)
  have init y : I y 0 (Γ.mem y) :=
    ⟨⟨0,.refl _ _ _⟩,fun _ h => (Nat.not_lt_zero _ h).elim,fun j _ => hd y j⟩
  refine (Work.walk (U:=fun y i => bill F h (u y) ((q y).atBand i)) n init ?_).post
    fun _ _ hw => ⟨hw.stable,fun j => hw.done j j.isLt⟩
  intro Y Δ f w i ci hi H
  let y' y := u (f y)
  let j y : Fin (samples (y' y) (q (f y))) := ⟨i y,hi y⟩
  have hk := (hs.scope w).add (ci.mul ((volume_fast (u:=u) t e).scope w))
  have hcount y := ((H y).stable.read (show countAt (y' y)<loc (f y) from
    (ok (f y)).start)).trans (g (f y))
  have k := one_scan (u:=y') (q:=fun y => (q (f y)).atBand (i y))
    (D:=fun y => D (f y) (j y)) (t.trans w)
    ((e.scope w).atBand (i:=i) ci) (fun y => (ok _).ok (hi y)) (fun y => qc (f y)) hcount
    hk (fun y => (ok _).endAt (hi y)) (fun y => (H y).left (j y) le_rfl)
    hk (fun y => (ok _).endAt (hi y))
  exact k.post fun y _ hv => (H y).next (ok _) (hi y) hv.1 hv.2

end WideJob
end

end BSV2.RAM.Main.Job
