import BSV2.PolyRowDivisor
import BSV2.LunaSelectVDenseExt
import BSV2.LunaMovesVDenseRaw

/-! A literal row contains a table for multiplication by the representative followed by a table for reduction modulo its monic relation. -/
namespace BSV2.Appendix.Product.Tape.Fixed
open BSV2.RAM BSV2.RAM.Gen BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Scope X} {b l : ℕ} [NeZero b] {z : ZMod b}
  {n u d t B T : X → ℕ} {P Q : X → Mem → Prop} {q : Cmd}
  {v : ∀ x, Fin (u x) → ZMod b}

open Polynomial AdjoinRoot

def operandLength (u : ℕ) := u+room u
def rowLength (e : ℕ) := operandLength (2*e)+divisorLength (2*e)

noncomputable def rowMap (b e a : ℕ) (w : Mem) :=
  extMap b e (Flat.atBase a w) (Flat.atBase (a+operandLength (2*e)) w)

def rowCount (e : ℕ) := gateLimit (2*e)+reduceLimit (2*e)

theorem dense_row (hu : DenseValue Γ u) : DenseValue Γ (fun x => rowLength (u x)) := by
  have h := (DenseValue.const 2).mul hu
  exact (h.add (dense_room h.1 h.2)).add (dense_divisor h)

variable {F : X → Polynomial (ZMod b)} {E : Ext Γ F} {c : ∀ x, AdjoinRoot (F x)}

omit [NeZero b] in
theorem extension_strip [Fact (1<b)] (hl : l=2 ∨ l=3) (hz : z*(l:ZMod b)=1)
    (h : Elt E c) :
    Strip Γ (fun x => rowLength (F x).natDegree)
      (fun x a w =>
        (∀ y, rowMap b (F x).natDegree a w y =
          (E.basis x).encode (c x * (E.basis x).decode y)) ∧
        Feasible (rowMap b (F x).natDegree a w) (rowCount (F x).natDegree)) := by
  have hu := (DenseValue.const 2).mul (show DenseValue Γ _ from ⟨E.degree,E.small⟩)
  have op := operand_strip hl z hu h.rawDouble
  have dv := divisor_strip hl z hu E.monic E.pos
    (fun x => by have := E.pos x; omega) E.degree E.polyDouble
  refine (op.append dv).implies ?_
  intro x a w hw
  have hr : (E.basis x).relation = F x := Monic.basis_relation (E.monic x) (E.pos x)
  exact ⟨extMap_eq (E.basis x) (c x) (E.pos x) (E.monic x) rfl hr hl hz hw.1 hw.2,
    extMap_feasible (E.pos x) (E.monic x) rfl hl hz hw.1 hw.2⟩

end BSV2.Appendix.Product.Tape.Fixed
