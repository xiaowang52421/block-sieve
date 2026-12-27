import BSV2.GridRunFullCost
import BSV2.LunaReachGridLayout
import BSV2.LunaSectionGridCapacityProof

/-! The forward input vanishes outside its bitmap. A transposed computation is required to return the indicated coordinates, with no condition on unused output words. -/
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

variable {z : WideJob p d b} {rev : Bool} {D : Plate z} {m : Mem}

def inputReady (z : WideJob p d b) (rev : Bool) (D : Plate z) : Prop :=
  rev = false → maskPlate false z.val.P.support D = D

def resultSlot (rev : Bool) : ℕ := if rev then 2 else 1

def Outcome (z : WideJob p d b) (rev : Bool) (D : Plate z) (m : Mem) : Prop :=
  ∃ Y : Plate z, Groups (code z) m (slotAt z (resultSlot rev)) Y ∧
    ∀ g o, (rev = false ∨ o.1 ∈ z.val.P.support) → Y g o = fullImage z rev D g o

theorem Outcome.full (h : Groups (code z) m (slotAt z (resultSlot rev)) (fullImage z rev D)) :
    Outcome z rev D m := ⟨_,h,fun _ _ _ => rfl⟩

theorem Outcome.transpose (h : Groups (code z) m (slotAt z 2)
    (maskPlate false z.val.P.support (fullImage z true D))) :
    Outcome z true D m := by
  refine ⟨_,h,?_⟩
  intro g o he
  have hm : o.1 ∈ z.val.P.support := he.resolve_left (by decide)
  simp only [maskPlate,maskKeep,Bool.false_eq_true,↓reduceIte,hm]

theorem slot_below_temp (z : WideJob p d b) (j : ℕ) (hj : j < 8) :
    slotAt z j + extent z ≤ tempAt z :=
  (slotAt_before_flags z hj).trans (flagsAt_le_tempAt z)

structure Ready (F : Kernel (p^(d+1))) (c : ℕ) (z : WideJob p d b) : Prop where
  cap : Capacity F c 4 z
  space : tempAt z ≤ (z.val.n+2)^c
  count : z.val.packs ≤ (z.val.n+2)^c
  bands : (SparseCount.divisor (2*clockAt z) (ell z.val.n))^2 ≤ H z.val.n

open Filter

theorem ready_eventually (F : Kernel (p^(d+1))) (b : Family p d) :
    ∃ c, ∀ᶠ n : ℕ in atTop, ∀ z : WideJob p d b, z.val.n = n → Ready F c z := by
  let t := ((frame p d b).restrict (fun z : WideJob p d b => z.val)).live
  obtain ⟨r,hr⟩ := (tempAt_frozen (u:=id) t).num.wide
  obtain ⟨s,hs⟩ := ((shape b).lines t).wide
  obtain ⟨R,B,hR⟩ := capacity F b 4
  refine ⟨max R (max r s),?_⟩
  filter_upwards [eventually_ge_atTop B,divisor_clock_sq_le_height_eventually b] with n hn hd
  intro z hz
  subst n
  exact ⟨hR _ (le_max_left ..) z hn,
    (hr z).trans (Nat.pow_le_pow_right (by change 0 < z.val.n+2; omega) (by omega)),
    (hs z).trans (Nat.pow_le_pow_right (by change 0 < z.val.n+2; omega) (by omega)),hd z rfl⟩

theorem dense_result [Fact p.Prime] [Fact (1<p^(d+1))]
    {F : Kernel (p^(d+1))} {c : ℕ} {A : ∀ i, Plate (u i)}
    (t : Live (frame p d b) Γ (fun y => (u y).val)) (rev : Bool)
    (qc : ∀ y, Ready F c (u y)) (hd : ∀ y, Groups (code (u y)) (Γ.mem y) (slotAt (u y) 0) (A y)) :
    Work Γ (fun y => fullCost F 4 (u y)) (fun y w => Outcome (u y) rev (A y) w) := by
  have ok y := entire_ok (u y) ((baseAt_le_slotAt (u y) 8).trans (flagsAt_le_tempAt (u y)))
    rev (qc y).space (qc y).count
  exact (dense (D:=A) t (fun y => (qc y).cap) (tempAt_frozen t) ok (slotAt_frozen t 0)
    (fun y => slot_below_temp (u y) 0 (by decide)) hd (slotAt_frozen t (resultSlot rev))
    (fun y => slot_below_temp (u y) _ (by unfold resultSlot; split <;> decide))).post
    fun _ _ h => Outcome.full h.2

end WideJob
end

end BSV2.RAM.GridRun.Job
