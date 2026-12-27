import BSV2.GridRunProgram
import BSV2.RAMImage

/-! Recover each of the r logical right hand sides, including the partially filled final word. The reverse answers are transposes over the base ring. -/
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

open Appendix.Product.Machine.Scale.Compact.Chain (oriented)

abbrev Arrays (z : WideJob p d b) := Fin z.val.P.r → Site z → ZMod (p^(d+1))

def blockIndex (z : WideJob p d b) (i : Fin z.val.P.r) : Fin z.val.packs :=
  ⟨i.val/z.val.lanes,(Nat.div_lt_iff_lt_mul (lanes_pos ..)).mpr
    (i.isLt.trans_le (chunk_cover _ (lanes_pos ..)))⟩

def laneIndex (z : WideJob p d b) (i : Fin z.val.P.r) : Fin z.val.lanes :=
  ⟨i.val%z.val.lanes,Nat.mod_lt _ (lanes_pos ..)⟩

def compact (z : WideJob p d b) (D : Arrays z) : Plate z := fun g o l =>
  if h : g.val*z.val.lanes+l.val < z.val.P.r then D ⟨_,h⟩ o else 0

theorem compact_at (z : WideJob p d b) (D : Arrays z) (i : Fin z.val.P.r) (o : Site z) :
    compact z D (blockIndex z i) o (laneIndex z i) = D i o := by
  have hj : (blockIndex z i).val*z.val.lanes+(laneIndex z i).val = i.val :=
    Nat.div_add_mod' i.val z.val.lanes
  have h := hj.trans_lt i.isLt
  rw [compact, dite_eq_left h]
  exact congrArg (fun k => D k o) (Fin.ext hj)

def supported (z : WideJob p d b) (rev : Bool) (D : Arrays z) : Prop :=
  rev = false → ∀ i o, o.1 ∉ z.val.P.support → D i o = 0

theorem input_compact {z : WideJob p d b} {rev : Bool} {D : Arrays z} (h : supported z rev D) :
    inputReady z rev (compact z D) := by
  intro hf
  funext g o l
  by_cases ho : o.1 ∈ z.val.P.support
  · simp [maskPlate,maskKeep,ho]
  simp only [maskPlate,maskKeep,Bool.false_eq_true,↓reduceIte,ho,Pi.zero_apply,compact]
  split
  · exact (h hf _ o ho).symm
  rfl

def wordAddress (z : WideJob p d b) (slot : ℕ) (i : Fin z.val.P.r) (o : Site z) :=
  slotAt z slot + (blockIndex z i).val*(points z*rankAt z) +
    (code z o.1).val*rankAt z + o.2.val

def productMap (z : WideJob p d b) (rev : Bool) : MapAt z :=
  oriented rev ((ambient z).expandMatrix (Tensor.product ((engine p d b).factors z)))

theorem full_lane (z : WideJob p d b) (rev : Bool) (D : Arrays z) (i : Fin z.val.P.r)
    (o : Site z) :
    fullImage z rev (compact z D) (blockIndex z i) o (laneIndex z i) =
      (productMap z rev).mulVec (D i) o := by
  unfold fullImage matrixPlate
  rw [intervalAction_full]
  simp only [compact_at, productMap]

theorem Outcome.word {z : WideJob p d b} {rev : Bool} {D : Arrays z} {w : Mem}
    (q : Outcome z rev (compact z D) w) (i : Fin z.val.P.r) (o : Site z)
    (ho : rev = false ∨ o.1 ∈ z.val.P.support) (a : ZMod (p^(d+1))) :
    (w (wordAddress z (resultSlot rev) i o)).testBit
      (a.val*z.val.lanes+(laneIndex z i).val) = true ↔ (productMap z rev).mulVec (D i) o = a := by
  obtain ⟨Y,hY,he⟩ := q
  have eq := (hY (blockIndex z i) o.1 o.2).2 a (laneIndex z i)
  rw [← full_lane]
  exact eq.trans (by rw [← he _ _ ho]; rfl)

end WideJob
end

end BSV2.RAM.GridRun.Job
