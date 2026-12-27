import BSV2.LunaSpaceReturn
import BSV2.RAMBuffersBasic

/-! Commit a result from an ordinary buffer to the original layer. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]
variable {z : WideJob p d b} {rev : Bool} {j : ℕ} {m w v : Mem}

def discharged (z : WideJob p d b) (rev : Bool) (j : ℕ) (A : z.val.StripeRow) : Plate z :=
  if rev then maskPlate false (startSet z true j) (output z true j A) else output z false j A

theorem Installed.after (h : Installed z rev j m w) (hw : Above (baseAt z) w v) :
    Installed z rev j m v := by
  obtain ⟨_,hk⟩ := hw
  exact h.advance hk le_rfl

variable {X : Type} {Γ : Frame X} {u : X → WideJob p d b} {J : X → ℕ}
  {M : X → Mem} {C : ∀ y, Buffers (u y)} {A : ∀ y, (u y).val.StripeRow} {i k : ℕ}

theorem finish_buffer (t : Live (frame p d b) Γ (fun y => (u y).val))
    (hi : i < 13) (hj : Frozen Γ J) (he : ∀ y, J y < H (u y).val.n+3)
    (hk : k < 8) (ins : ∀ y, Installed (u y) rev (J y) (M y) (Γ.mem y))
    (st : ∀ y, Stores (u y) rev (J y) (C y) (Γ.mem y))
    (hd : ∀ y, C y k = some (discharged (u y) rev (J y) (A y))) :
    Work Γ (fun y => (u y).val.layerSize) (fun y w =>
      (u y).val.Changed i (J y) (M y) w ∧
      (u y).val.LayerStored w i (J y) ((u y).val.applyRow rev (J y) (A y))) := by
  have hs y := safe_slotAt (u y) k
  have ht y := (ins y).paths
  have hm y := (ins y).flags
  cases rev
  · have ho y : Groups (code (u y)) (Γ.mem y) (slotAt (u y) k) (output (u y) false (J y) (A y)) :=
      (st y).2 k hk _ (hd y)
    refine (store_back t hi hj he (tables.scope t) (slotAt_frozen t k) hs ht hm ho).post ?_
    intro y w hw
    exact ⟨(ins y).commit hw.1 hi,hw.2⟩
  · have ho y : Groups (code (u y)) (Γ.mem y) (slotAt (u y) k)
        (maskPlate false (startSet (u y) true (J y)) (output (u y) true (J y) (A y))) :=
      (st y).2 k hk _ (hd y)
    refine (store_back_reverse t hi hj he (tables.scope t) (slotAt_frozen t k) hs ht hm ho).post ?_
    intro y w hw
    exact ⟨(ins y).commit hw.1 hi,hw.2⟩

end
end BSV2.RAM.Main.Job.WideJob

