import BSV2.LunaScaleGridScatter
import BSV2.LunaSpaceGridTourCommit
import BSV2.RAMScaledWalk

/-! A grid update preserves the prefix and the accumulated plate. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open BSV2.RAM BSV2.Appendix.Gen.Emit
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} {X : Type} {Γ : Frame X}
variable {z : WideJob p d b} {m w w' : Mem}
variable {u : X → WideJob p d b} {D A₀ B : ∀ y, Plate (u y)} {dst loc R S : X → ℕ}
def Updating (z : WideJob p d b) (dst loc : ℕ) (D : Plate z) (m w : Mem) :=
  Commit loc dst (extent z) m w ∧ Groups (code z) w dst D

theorem Updating.trans {dst loc : ℕ} {A B : Plate z} {w' : Mem}
    (r : Updating z dst loc A m w) (s : Updating z dst loc B w w') :
    Updating z dst loc B m w' := ⟨r.1.trans s.1,s.2⟩

def Accrues (Γ : Frame X) (u : X → WideJob p d b) (dst loc R : X → ℕ)
    (B : ∀ y, Plate (u y)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : Frame Y⦄ ⦃f : Y → X⦄, Live Γ Δ f →
    ∀ A : ∀ y, Plate (u (f y)),
    (∀ y, Updating (u (f y)) (dst (f y)) (loc (f y)) (A y) (Γ.mem (f y)) (Δ.mem y)) →
    Scaled Δ (fun y => limit (u (f y)).val.n) (fun y => R (f y))
      (fun y w => Updating (u (f y)) (dst (f y)) (loc (f y))
        (A y + B (f y)) (Δ.mem y) w)

theorem Accrues.apply (h : Accrues Γ u dst loc R B)
    (ha : ∀ y, Groups (code (u y)) (Γ.mem y) (dst y) (A₀ y)) :
    Scaled Γ (fun y => limit (u y).val.n) R
      (fun y w => Updating (u y) (dst y) (loc y) (A₀ y+B y) (Γ.mem y) w) :=
  h (.refl Γ) A₀ (fun y => ⟨Commit.refl _ _ _ _,ha y⟩)

theorem Accrues.congr (h : Accrues Γ u dst loc R B) (e : ∀ y, B y = D y) :
    Accrues Γ u dst loc R D := (funext e : B = D) ▸ h

theorem Accrues.mono (h : Accrues Γ u dst loc R B) (e : ∀ y, R y ≤ S y) :
    Accrues Γ u dst loc S B :=
  fun _ _ _ t A q => (h t A q).mono fun _ => e _

end
end BSV2.RAM.GridRun.Job.WideJob



