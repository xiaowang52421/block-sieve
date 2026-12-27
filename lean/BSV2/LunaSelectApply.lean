import BSV2.LunaSelectFlags
import BSV2.LunaSpaceMask
import BSV2.RAMSampleCommit

/-! Generate the complete exception bitmap and apply either polarity to a plate. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable [Fact (1<p^(d+1))]
variable {u : X → WideJob p d b} {q : X → Request} {s src dst loc : X → ℕ}
  {D : ∀ y, Plate (u y)}

theorem apply_outliers_keep (neg : Bool) (h : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (e : Express Γ q)
    (hs : Frozen Γ s) (ha : Frozen Γ src) (hd : Frozen Γ dst) (hl : Frozen Γ loc)
    (bound : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y)))
    (src_bound : ∀ y, src y+extent (u y) ≤ loc y)
    (dst_bound : ∀ y, dst y+extent (u y) ≤ loc y)
    (stored : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + extent (u y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (maskPlate neg (outliers (u y) (q y) (s y)) (D y)) ∧
      Groups (code (u y)) w (src y) (D y) ∧
      RAM.Flags w (loc y) (outlierCodes (u y) (q y) (s y))) := by
  refine (compile_outliers h t e hl hs bound before).seq (S:=fun y => extent (u y)) ?_
  intro Y Δ f v V
  have old : ∀ y, Groups (code (u (f y))) (Δ.mem y) (src (f y)) (D (f y)) :=
    fun y => hold (stored _) (V y).1 (src_bound _)
  have run := mask_plate neg (u:=fun y => u (f y)) (t.trans v)
    (ha.scope v) (hd.scope v) (hl.scope v)
    (fun y => outliers (u (f y)) (q (f y)) (s (f y))) (fun y => D (f y))
    old (fun y => (V y).2) (fun y => sep _) (fun y => .inr (dst_bound _))
  exact run.post fun y w hw =>
    ⟨⟨_,(V y).1,hw.1⟩,hw.2,
      (old y).retain ((sep _).keep hw.1),
      ((V y).2).retain hw.1 (.inr (dst_bound _))⟩

theorem apply_outliers (neg : Bool) (h : ℕ)
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (e : Express Γ q)
    (hs : Frozen Γ s) (ha : Frozen Γ src) (hd : Frozen Γ dst) (hl : Frozen Γ loc)
    (bound : ∀ y, s y ≤ H (u y).val.n) (before : ∀ y, (q y).ref < clockAt (u y))
    (sep : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y)))
    (src_bound : ∀ y, src y+extent (u y) ≤ loc y)
    (dst_bound : ∀ y, dst y+extent (u y) ≤ loc y)
    (stored : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y)) :
    Work Γ (fun y => (u y).val.cold h + extent (u y)) (fun y w =>
      Commit (loc y) (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (maskPlate neg (outliers (u y) (q y) (s y)) (D y))) :=
  (apply_outliers_keep neg h t e hs ha hd hl bound before sep src_bound dst_bound stored).post
    (fun _ _ hw => ⟨hw.1,hw.2.1⟩)

end WideJob
end
end BSV2.RAM.Main.Job
