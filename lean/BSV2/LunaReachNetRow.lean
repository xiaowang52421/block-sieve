import BSV2.PolyRowExtension
import BSV2.LunaReachNetExt

/-! A row carries both its mathematical specification and its explicit physical network. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2 BSV2.RAM BSV2.RAM.Gen BSV2.Appendix.Gen.Emit
open Polynomial AdjoinRoot
noncomputable section

def rowNet (b e a : ℕ) (w : Mem) : Net (ZMod b) (Fin e) (Fin e) :=
  extNet b e (Flat.atBase a w) (Flat.atBase (a+operandLength (2*e)) w)

variable {b e l a : ℕ}
  {w : Mem} {Q : Polynomial (ZMod b)} {z : ZMod b} {v : Fin (2*e) → ZMod b}

theorem rowNet_run (h₁ : Recorded l z (Flat.atBase a w) (2*e) (2*e) v)
    (h₂ : Prepared l z (2*e) Q (Flat.atBase (a+operandLength (2*e)) w)) :
    (rowNet b e a w).run = rowMap b e a w := extNet_run h₁ h₂

theorem rowNet_size (h₁ : Recorded l z (Flat.atBase a w) (2*e) (2*e) v)
    (h₂ : Prepared l z (2*e) Q (Flat.atBase (a+operandLength (2*e)) w)) :
    (rowNet b e a w).size ≤ rowCount e := extNet_size h₁ h₂

variable {X : Type} {Γ : Scope X} {F : X → Polynomial (ZMod b)}
  {E : Ext Γ F} {c : ∀ x, AdjoinRoot (F x)}

theorem extension_net_strip [Fact (1<b)] (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (h : Elt E c) :
    Strip Γ (fun x => rowLength (F x).natDegree)
      (fun x a w =>
        (∀ y, rowMap b (F x).natDegree a w y =
          (E.basis x).encode (c x * (E.basis x).decode y)) ∧
        Feasible (rowMap b (F x).natDegree a w) (rowCount (F x).natDegree) ∧
        (rowNet b (F x).natDegree a w).run = rowMap b (F x).natDegree a w ∧
        (rowNet b (F x).natDegree a w).size ≤ rowCount (F x).natDegree) := by
  have hu := (DenseValue.const 2).mul (show DenseValue Γ _ from ⟨E.degree,E.small⟩)
  have op := operand_strip hl z hu h.rawDouble
  have dv := divisor_strip hl z hu E.monic E.pos
    (fun x => by have := E.pos x; omega) E.degree E.polyDouble
  refine (op.append dv).implies ?_
  intro x a w hw
  have hr : (E.basis x).relation = F x := Monic.basis_relation (E.monic x) (E.pos x)
  exact ⟨extMap_eq (E.basis x) (c x) (E.pos x) (E.monic x) rfl hr hl hz hw.1 hw.2,
    extMap_feasible (E.pos x) (E.monic x) rfl hl hz hw.1 hw.2,
    rowNet_run hw.1 hw.2,rowNet_size hw.1 hw.2⟩

end
end BSV2.Appendix.Product.Tape.Fixed

