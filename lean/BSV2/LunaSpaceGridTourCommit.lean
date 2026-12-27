import BSV2.GridRunSpans

/-! Compose disjoint writes to a designated range above a preserved prefix. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Appendix.Gen.Emit
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d} {z : WideJob p d b} {m v w : Mem}

namespace Commit
variable {a t l : ℕ}

theorem refl (a t l : ℕ) (m : Mem) : Commit a t l m m :=
  ⟨m,⟨0,Keeps.refl _ _ _⟩,Keeps.refl _ _ _⟩

theorem trans (h : Commit a t l m v) (g : Commit a t l v w) : Commit a t l m w := by
  obtain ⟨u,⟨i,hi⟩,hu⟩ := h
  obtain ⟨q,⟨j,hj⟩,hv⟩ := g
  refine ⟨fun x => if x<t ∨ t+l≤x then w x else m x,⟨i+j,?_⟩,?_⟩
  · intro x hx
    dsimp only
    split
    · next h => rw [hv x h,hj x (by omega),hu x h,hi x (by omega)]
    rfl
  intro x hx
  dsimp only
  rw [ite_eq_left hx]

theorem preserve {D : Plate z} {r : ℕ} (h : Commit a t l m w)
    (hs : Groups (code z) m r D) (lo : r+extent z≤a) (sep : Separate r (extent z) t l) :
    Groups (code z) w r D := by
  apply hs.retain
  intro x hx hi
  change x < r+extent z at hi
  unfold Separate at sep
  exact h.read (hi.trans_le lo) (by omega)

end Commit
end
end BSV2.RAM.GridRun.Job.WideJob
