import BSV2.GenStrip
import BSV2.GenTickEntry
import BSV2.AppendixScaleFactoryBare

/-! Convert the ring coordinates and the optional letter encoding to
the machine interface, including the polynomial extension relation. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

open Appendix.Product Appendix.Product.Machine

noncomputable def Ext.basis (E : Ext Γ Q) (x : A) :
    PowerVec (ZMod b) (AdjoinRoot (Q x)) (Q x).natDegree :=
  PowerVec.ofBasis (powerBasis' (E.monic x))

theorem Elt.raw {z : ∀ x, AdjoinRoot (Q x)} (h : Elt E z) :
    Strip Γ (fun x => (Q x).natDegree)
      (fun x a w => Raw w a ((E.basis x).encode (z x))) :=
  ⟨_,h.column,fun _ _ _ p j => p _ j.isLt⟩

theorem Ext.poly [Fact (1<b)] (E : Ext Γ Q) :
    Strip Γ (fun x => (Q x).natDegree)
      (fun x a w => Raw w a (Appendix.Product.Monic.forward (E.basis x).relation
        (Q x).natDegree)) := by
  refine ⟨_,E.column,?_⟩
  intro x a w p
  have e : (E.basis x).relation=Q x :=
    Appendix.Product.Monic.basis_relation (E.monic x) (E.pos x)
  rw [e]
  exact fun j => p _ j.isLt

theorem Book.Maybe.encoded {T : ∀ x, Match (I x)}
    (h : D.Maybe (fun x => (T x).get (i x))) :
    Calc Γ (fun x => Grid.Clock.encoded (D.key x) (T x) (i x)) := by
  apply (h.blank.ite (.const 0) (h.calc.add (.const 1))).congr
  intro x
  unfold Grid.Clock.encoded Book.pack
  cases (T x).get (i x) <;> simp [Book.num]

end BSV2.RAM.Gen
