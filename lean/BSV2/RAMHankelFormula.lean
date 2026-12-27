import BSV2.RAMHankelWindow

/-! Exact base-ring matrix entries of the product algorithm. One polynomial per tag and packed cell. -/
namespace BSV2.RAM.Hankel
open Finset Planes RowMem Appendix.Gen.Emit Appendix.Product.Machine
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
variable {b : ℕ} {L M Q U : ℕ} {m w : Mem} {a d p : ℕ}

namespace Plan
variable (P : Plan b)

theorem entry (D : Data b L P.inputs M) (r : Fin P.outputs) (g : Fin M)
    (t : Fin P.tags) (l : Fin L) :
    P.products D (digit t g) (P.address r) l =
      ∑ j : Fin P.count,
        (P.pre t j.val * D (P.atInput t j) g l) * P.core t ((P.shift r).val+j.val) := by
  unfold products
  rw [lane_product]
  refine (window P.valid _ _ (P.core t) ?_ ?_ (P.shift r)).trans ?_
  · intro i
    simp only [second,(digit_split ..).1,width]
  · intro i hi
    simp only [first,hi,↓reduceDIte]
    rfl
  refine sum_congr rfl fun j _ => ?_
  simp only [first,Fin.val_castLE,j.isLt,↓reduceDIte,(digit_split ..).1,(digit_split ..).2]

theorem formula (D : Data b L P.inputs M) (r : Fin P.outputs) (g : Fin M) (l : Fin L) :
    P.act D r g l =
      ∑ h : Fin P.terms, ∑ j : Fin P.count,
        P.post (P.atOutput r h) (P.shift r).val *
          ((P.pre (P.atOutput r h) j.val * D (P.atInput (P.atOutput r h) j) g l) *
            P.core (P.atOutput r h) ((P.shift r).val+j.val)) := by
  unfold act combine
  rw [Finset.sum_apply]
  refine sum_congr rfl fun h _ => ?_
  rw [entry,mul_sum]

end Plan

end BSV2.RAM.Hankel
