import BSV2.RAMDotRun

/-! Equivalence between packed rows and a contiguous sequence of words. Used for in-place operations. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes RowMem
open Appendix.Product.Machine.Scale (Groups)
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {b : ℕ} [NeZero b] {L a z k N M U : X → ℕ}

namespace PackedRows
variable {L k N U a : ℕ} {m : Mem}

def words (D : Rows b L k N U) (i : Fin (k*(N*U))) :=
  D i.divNat (i.modNat.divNat,i.modNat.modNat)

omit [NeZero b] in
theorem line {D : Rows b L k N U} :
    PackedRows m a D ↔ ∀ i, Rep (words D i) (m (a+i.val)) := by
  constructor
  · intro h i
    obtain ⟨j,r,rfl⟩ : ∃ j r, digit j r=i := ⟨_,_,digit_join i⟩
    obtain ⟨x,y,rfl⟩ : ∃ x y, digit x y=r := ⟨_,_,digit_join r⟩
    simp only [words,(digit_split ..).1,(digit_split ..).2]
    simpa only [digit,Nat.add_assoc] using h j x y
  intro h i j r
  have q := h (digit i (digit j r))
  simp only [words,(digit_split ..).1,(digit_split ..).2] at q
  simpa only [digit,Nat.add_assoc] using q

end PackedRows

end BSV2.RAM
