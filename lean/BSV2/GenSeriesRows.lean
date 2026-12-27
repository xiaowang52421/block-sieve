import BSV2.GenCodeBasis

/-! Variable-length lists of extension elements, exposed as the rows of an array of basis coordinates. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

noncomputable def sequenceDigits (E : Ext Γ Q) (V : ∀ x, ℕ → AdjoinRoot (Q x)) (x : A) (i j : ℕ) :=
  (coord (E.monic x) (V x i) j).val

def Values (E : Ext Γ Q) (m : A → ℕ) (V : ∀ x, ℕ → AdjoinRoot (Q x)) :=
  Rows Γ m (fun x => (Q x).natDegree) (sequenceDigits E V)

namespace Values

theorem scope (h : Values E m V) (t : Link Γ Δ f) :
    Values (E.scope t) (fun y => m (f y)) (fun y => V (f y)) := Rows.scope h t

theorem get (h : Values E m V) (ci : Calc Γ i) (hi : ∀ x, i x<m x) :
    Elt E (fun x => V x (i x)) := Rows.get h ci hi

theorem table (h : Values E m V) :
    Table Γ (fun x => m x*(Q x).natDegree)
      (flat (fun x => (Q x).natDegree) (sequenceDigits E V)) :=
  Rows.table h E.degree

theorem from_table (h : Table Γ (fun x => m x*(Q x).natDegree)
    (flat (fun x => (Q x).natDegree) (sequenceDigits E V))) :
    Values E m V := Table.rows h E.degree

theorem make (w : ∀ {B : Type} {Δ : Scope B} {f : B → A}, ∀ t : Link Γ Δ f,
    ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y < m (f y)) →
      Elt (E.scope t) (fun y => V (f y) (i y))) : Values E m V :=
  fun _ _ _ t _ ci hi => w t ci hi

end Values

end BSV2.RAM.Gen
