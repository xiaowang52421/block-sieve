import BSV2.GenTickRotor

/-! Generate all the chirp coefficients and the Gauss normalizer
by bounded ring arithmetic. The exponent need not be a machine constant. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {Z : ∀ x, Phase (AdjoinRoot (Q x)) (n x)}
  {Y : ∀ x, Phase (AdjoinRoot (Q x)) (m x)} {l : ℕ} {k : A → ℕ}
variable [Fact (1<b)]

namespace Rotor

theorem chirp (h : Rotor E Z) (cm : Calc Γ m) (sm : Short Γ.toFrame m) :
    Elt E (fun x => (Z x).chirp (m x)) := by
  have c := h.count.quot (.const 2) (fun _ => by decide)
  have s : Short Γ.toFrame (fun x => n x/2) := h.small.mono fun _ => Nat.div_le_self ..
  exact h.root.pow ((c.add (.const 1)).mul (cm.mul cm)) ((s.add (.const 1)).mul (sm.mul sm))

theorem entries (h : Rotor E Z) :
    h.book.Values E (fun x i => (Z x).chirp i.val) := by
  intro B Δ f t i hi
  exact (h.scope t).chirp hi.calc ((h.book.scope t).index_short i)

theorem undo (h : Rotor E Z) :
    h.book.Values E (fun x i => (Z x).undo i.val) := by
  intro B Δ f t i hi
  exact (h.entries t hi).pow ((h.count.scope t).sub (.const 1))
    ((t.short h.small).mono fun _ => Nat.sub_le ..)

theorem normalize (h : Rotor E Z) (e : UnitOps E) (ho : ∀ x, n x%2=1) :
    Elt E (fun x => (Z x).normalize) := by
  have g : Elt E (fun x => (Z x).gauss) := Book.Values.sum (cn:=h.count)
    (sn:=h.small) h.entries
  exact ((h.inv e).mul g).inv_unique e fun _ => (Z _).normalizes (ho _)

theorem image (h : Rotor E Z) {w : ∀ x, Fin (n x) → AdjoinRoot (Q x)}
    (hw : h.book.Values E w) :
    h.book.Values E (fun x => (Z x).forwardMatrix.mulVec (w x)) := by
  intro B Δ f t i hi
  let v y j := (Z (f y)).forwardMatrix (i y) j * w (f y) j
  have hv : (h.scope t).book.Values (E.scope t) v := by
    intro C Θ g u j hj
    let l := t.trans u
    have a := hi.calc.scope u
    have k := (h.root.scope l).pow (a.mul hj.calc)
      ((l.short h.small).mul (l.short h.small) |>.mono (fun z =>
        Nat.mul_le_mul (i (g z)).isLt.le (j z).isLt.le))
    exact k.mul (hw l hj)
  exact Book.Values.sum (cn:=h.count.scope t) (sn:=t.short h.small) hv

theorem kernel (h : Rotor E Z) (p : Rotor E Y) :
    p.book.Values E (fun x => (Z x).kernel (m x)) := by
  intro B Δ f t i hi
  exact (h.scope t).chirp hi.calc ((p.book.scope t).index_short i)

end Rotor

end BSV2.RAM.Gen
