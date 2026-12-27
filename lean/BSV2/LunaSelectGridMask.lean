import BSV2.LunaScaleGridRead
import BSV2.LunaSelectGridTail
import BSV2.LunaSpaceGridShape
import BSV2.RAMBatchCopy

/-! Copy the packed physical plate through a stored address mask. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit BSV2.RAM.Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open scoped Classical
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact (1 < p^(d+1))]
variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {src dst bitmap : X → ℕ}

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
  let : NeZero (p^(d+1)) := ⟨by have := (Fact.out : 1 < p^(d+1)); omega⟩
  refine (Work.rows (D:=fun y => flattenRows (code (u y)) (maskPlate neg (S y) (D y)))
    hd (((Job.shape b).lines.scope t).num) (point_count (u:=u) t)
    (order_fast (u:=u) t) ?_).post ?_
  · intro Y Δ f v i j l ci cj cl K
    have hflag : Test Δ (fun y => (code (u (f y))).symm (j y) ∈ S (f y)) :=
      (Flags.test (S:=fun y => (S (f y)).map (code (u (f y))).toEmbedding) (i:=j)
        (fun y => (hM _).retain (K y) (sm _)) (hm v) cj).congr (fun y => by simp)
    have htest : Test Δ (fun y => maskKeep neg (S (f y)) ((code (u (f y))).symm (j y))) := by
      cases neg
      · exact hflag.congr (fun _ => Iff.rfl)
      · exact hflag.not.congr (fun _ => Iff.rfl)
    have hv := PackedRows.read
      (D:=fun y => flattenRows (code (u (f y))) (D (f y))) (i:=i) (j:=j) (l:=l)
      (hs v) (point_count (u:=fun y => u (f y)) (t.trans v)).num
      (order_fast (u:=fun y => u (f y)) (t.trans v)).num
      (v.wide (t.wide (Job.bitSpace b _))) ci cj cl
      (fun y => (flatten_iff.mpr (hD _)).retain ((sd _).keep (K y)))
    exact (PackedQuery.guard htest hv (((Job.width b).scope (t.trans v)).num)
      (v.wide (t.wide (Job.bitSpace b _)))).congr (fun _ => rfl)
  exact fun _ _ h => ⟨h.1,flatten_iff.mp h.2⟩

end
end BSV2.RAM.GridRun.Job.WideJob
