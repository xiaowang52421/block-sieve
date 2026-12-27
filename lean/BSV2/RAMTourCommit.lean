import BSV2.RAMPlateRun
import BSV2.RAMWorkBranch

/-! Frame rules for repeated contributions into a single accumulator, with a scratch range that may vary at each iteration. -/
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
variable [Fact (1<p^(d+1))]
variable {z : WideJob p d b} {v : Request} {β i j a : ℕ} {m w : Mem}
variable {q : X → Request} {s l loc : X → ℕ}
variable {e : ∀ x, AtScale (u x) (q x) (s x) (l x)}
  {k : ∀ x, Fin (points (u x))} {dst area : X → ℕ}
open RowMem
variable {src : X → ℕ}

namespace Commit
variable {t l r : ℕ} {v₀ : Mem}

theorem refl (a t l : ℕ) (m : Mem) : Commit a t l m m :=
  ⟨m,⟨0,Keeps.refl _ _ _⟩,Keeps.refl _ _ _⟩

theorem trans (h : Commit a t l m v₀) (g : Commit a t l v₀ w) : Commit a t l m w := by
  obtain ⟨u,⟨i,hi⟩,hu⟩ := h
  obtain ⟨v,⟨j,hj⟩,hv⟩ := g
  refine ⟨fun x => if x<t ∨ t+l≤x then w x else m x,⟨i+j,?_⟩,?_⟩
  · intro x hx
    dsimp only
    split
    · next h =>
      rw [hv x h,hj x (by omega),hu x h,hi x (by omega)]
    rfl
  intro x hx
  dsimp only
  rw [ite_eq_left hx]

omit [Fact (1<p^(d+1))] in
theorem preserve {D : Plate z} (h : Commit a t l m w)
    (hs : Groups (code z) m r D) (lo : r+extent z≤a) (sep : Separate r (extent z) t l) :
    Groups (code z) w r D := by
  apply hs.retain
  intro x hx hi
  change x < r+extent z at hi
  unfold Separate at sep
  exact h.read (hi.trans_le lo) (by omega)

end Commit

end WideJob
end

end BSV2.RAM.Main.Job
