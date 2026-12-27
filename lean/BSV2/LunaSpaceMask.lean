import BSV2.RAMPlateBuffer
import BSV2.RAMBatchMove

/-! Copy a plate through an address bitmap, with either polarity. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y}
variable {u : X → WideJob p d b} {src dst bitmap : X → ℕ}

def maskKeep {I : Type} [DecidableEq I] (neg : Bool) (S : Finset I) (x : I) : Prop :=
  if neg then x ∉ S else x ∈ S

instance {I : Type} [DecidableEq I] (neg : Bool) (S : Finset I) (x : I) :
    Decidable (maskKeep neg S x) := by
  unfold maskKeep
  split <;> infer_instance

def maskPlate {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) : Plate z :=
  fun g x => if maskKeep neg S x.1 then D g x else 0

theorem maskPlate_lane {z : WideJob p d b} (neg : Bool) (S : Finset (AddressAt z))
    (D : Plate z) (g : Fin z.val.packs) (l : Fin z.val.lanes) :
    (fun x : Site z => maskPlate neg S D g x l) =
      Row.pick (if neg then (Coding.strip (rankAt z) S)ᶜ else Coding.strip (rankAt z) S)
        (fun x => D g x l) := by
  classical
  funext x
  cases neg <;> by_cases hx : x.1 ∈ S <;>
    simp [maskPlate,maskKeep,Row.pick,Coding.strip,hx]

set_option maxHeartbeats 600000 in
theorem mask_plate (neg : Bool) (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hs : Frozen Γ src) (hd : Frozen Γ dst) (hm : Frozen Γ bitmap)
    (S : ∀ y, Finset (AddressAt (u y))) (D : ∀ y, Plate (u y))
    (hD : ∀ y, Groups (code (u y)) (Γ.mem y) (src y) (D y))
    (hM : ∀ y, Flags (Γ.mem y) (bitmap y) ((S y).map (code (u y)).toEmbedding))
    (sd : ∀ y, Separate (src y) (extent (u y)) (dst y) (extent (u y)))
    (sm : ∀ y, Separate (bitmap y) (points (u y)) (dst y) (extent (u y))) :
    Work Γ (fun y => extent (u y)) (fun y w =>
      Keeps (dst y) (extent (u y)) (Γ.mem y) w ∧
      Groups (code (u y)) w (dst y) (maskPlate neg (S y) (D y))) := by
  classical
  have : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  refine (Work.rows (D:=fun y => flattenRows (code (u y)) (maskPlate neg (S y) (D y)))
    hd (shape.lines t) (point_count (u:=u) t) (order_fast (u:=u) t)
    ?_).post ?_
  · intro Y Δ f v i j l ci cj cl H
    have hflag : Test Δ (fun y => (code (u (f y))).symm (j y) ∈ S (f y)) :=
      (Flags.test (S:=fun y => (S (f y)).map (code (u (f y))).toEmbedding) (i:=j)
        (fun y => (hM _).retain (H y) (sm _)) (hm v) cj).congr
        (fun y => by simp)
    have htest : Test Δ (fun y => maskKeep neg (S (f y)) ((code (u (f y))).symm (j y))) := by
      cases neg
      · exact hflag.congr (fun _ => Iff.rfl)
      · exact hflag.not.congr (fun _ => Iff.rfl)
    have hv := PackedRows.read
      (D:=fun y => flattenRows (code (u (f y))) (D (f y))) (i:=i) (j:=j) (l:=l)
      (hs v) (point_count (u:=fun y => u (f y)) (t.trans v)).num
      (order_fast (u:=fun y => u (f y)) (t.trans v)).num
      (v.wide (t.wide (bitSpace _))) ci cj cl
      (fun y => (flatten_iff.mpr (hD _)).retain ((sd _).keep (H y)))
    exact (PackedQuery.guard htest hv (width (t.trans v))
      (v.wide (t.wide (bitSpace _)))).congr (fun _ => rfl)
  · exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

end
end BSV2.RAM.Main.Job.WideJob


