import BSV2.GenShift

/-! Effective presentations of monic quotients, with changing base
polynomial but fixed coefficient ring. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {n i : A → ℕ} {Q : A → (ZMod b)[X]}
  {v w : ∀ x, AdjoinRoot (Q x)} {F : A → ℕ → ZMod b}

def Digits (Γ : Scope A) (n : A → ℕ) (F : A → ℕ → ZMod b) :=
  Table Γ n (fun x j => (F x j).val)

theorem Digits.scope (h : Digits Γ n F) (p : Link Γ Δ f) :
    Digits Δ (fun y => n (f y)) (fun y => F (f y)) := Table.scope h p

theorem Digits.get (h : Digits Γ n F) (ci : Calc Γ i) (hi : ∀ x, i x<n x) :
    Residue Γ (fun x => F x (i x)) := Table.get h ci hi

structure Ext (Γ : Scope A) (Q : A → (ZMod b)[X]) : Prop where
  monic : ∀ x, (Q x).Monic
  pos : ∀ x, 0 < (Q x).natDegree
  small : Short Γ.toFrame (fun x => (Q x).natDegree)
  degree : Calc Γ (fun x => (Q x).natDegree)
  coeff : Digits Γ (fun x => (Q x).natDegree) (fun x => (Q x).coeff)

theorem Ext.scope (E : Ext Γ Q) (p : Link Γ Δ f) : Ext Δ (fun y => Q (f y)) :=
  ⟨fun _ => E.monic _,fun _ => E.pos _,p.short E.small,E.degree.scope p,E.coeff.scope p⟩

def Elt (E : Ext Γ Q) (v : ∀ x, AdjoinRoot (Q x)) :=
  Digits Γ (fun x => (Q x).natDegree) (fun x => coord (E.monic x) (v x))

namespace Elt
variable {E : Ext Γ Q}

theorem scope (h : Elt E v) (p : Link Γ Δ f) : Elt (E.scope p) (fun y => v (f y)) :=
  Digits.scope h p

theorem get (h : Elt E v) (ci : Calc Γ i) (hi : ∀ x, i x<(Q x).natDegree) :
    Residue Γ (fun x => coord (E.monic x) (v x) (i x)) := Digits.get h ci hi

theorem congr (h : Elt E v) (he : ∀ x, v x=w x) : Elt E w := (funext he : v=w) ▸ h

theorem make (s : ∀ {B : Type} {Δ : Scope B} {f : B → A}, Link Γ Δ f →
    ∀ {i : B → ℕ}, Calc Δ i → (∀ y, i y<(Q (f y)).natDegree) →
      Residue Δ (fun y => coord (E.monic (f y)) (v (f y)) (i y))) : Elt E v := by
  intro B Δ f p i ci hi
  exact s p ci hi

theorem zero (E : Ext Γ Q) : Elt E (fun _ => 0) :=
  make fun {_ _ _} _ {_} _ _ => (Residue.const 0).congr fun _ => (coord.zero ..).symm

theorem add [NeZero b] (h : Elt E v) (k : Elt E w) : Elt E (fun x => v x+w x) :=
  make fun {_ _ _} p {_} ci hi => (((h.scope p).get ci hi).add ((k.scope p).get ci hi)).congr
    fun _ => (coord.add ..).symm

theorem sub [NeZero b] (h : Elt E v) (k : Elt E w) : Elt E (fun x => v x-w x) :=
  make fun {_ _ _} p {_} ci hi => (((h.scope p).get ci hi).sub ((k.scope p).get ci hi)).congr
    fun _ => (coord.sub ..).symm

theorem scale [NeZero b] {c : A → ZMod b} (h : Elt E v) (hc : Residue Γ c) :
    Elt E (fun x => of (Q x) (c x) * v x) :=
  make fun {_ _ _} p {_} ci hi => ((hc.scope p).mul ((h.scope p).get ci hi)).congr
    fun _ => (coord.scale ..).symm

end Elt
end BSV2.RAM.Gen
