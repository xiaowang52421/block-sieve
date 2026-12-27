import BSV2.RAMTourProject
import BSV2.RAMScaledWalk
import BSV2.LunaSpaceScatter

/-! A normal-edge computation is allowed to change the accumulating layer and its own scratch only. Its cost includes a fixed power of the generator bound. -/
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
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}
variable {D A₀ B : ∀ y, Plate (u y)} {R S len : X → ℕ}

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

end WideJob
end

end BSV2.RAM.Main.Job
