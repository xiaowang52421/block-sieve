import BSV2.GenTickPorts

/-! Inputs for a short transform. Only the root and length need
to be supplied. Its inverse scale follows from the actual unit test. -/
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

structure Rotor (E : Ext Γ Q) (Z : ∀ x, Phase (AdjoinRoot (Q x)) (n x)) : Prop where
  count : Calc Γ n
  small : Short Γ.toFrame n
  root : Elt E (fun x => (Z x).root)

theorem Elt.inv_unique {z v : ∀ x, AdjoinRoot (Q x)} (hz : Elt E z)
    (e : UnitOps E) (he : ∀ x, z x * v x = 1) : Elt E v := by
  apply (hz.inverse e).congr
  intro x
  have hu := isUnit_iff_exists_inv.mpr ⟨_,he x⟩
  exact hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans (he x).symm)

theorem Book.Values.sum [NeZero b] {cn : Calc Γ n} {sn : Short Γ.toFrame n}
    {w : ∀ x, Fin (n x) → AdjoinRoot (Q x)} (h : (Book.fin cn sn).Values E w) :
    Elt E (fun x => ∑ i, w x i) := by
  let F x i := if v : i<n x then w x ⟨i,v⟩ else 0
  have k : Elt E (fun x => ∑ i ∈ Finset.range (n x), F x i) := by
    apply Elt.sum (F:=F) E cn sn
    intro B Δ f t i ci hi
    exact (h t (i:=fun y => ⟨i y,hi y⟩) ci).congr fun y => by simp only [F,dite_eq_left (hi y)]
  exact k.congr fun x => (Finset.sum_fin_eq_sum_range (w x)).symm

namespace Rotor
variable (h : Rotor E Z)

def book (h : Rotor E Z) := Book.fin h.count h.small

theorem scope (h : Rotor E Z) (t : Link Γ Δ f) :
    Rotor (E.scope t) (fun y => Z (f y)) :=
  ⟨h.count.scope t,t.short h.small,h.root.scope t⟩

theorem mirror (h : Rotor E Z) :
    h.book.Sends h.book (fun x => (Z x).mirror) := by
  intro B Δ f t i hi
  have c := h.count.scope t
  exact (c.sub hi.calc).rem c (fun y => (Z (f y)).pos)

variable [Fact (1<b)]

theorem inv (h : Rotor E Z) (e : UnitOps E) : Elt E (fun x => (Z x).inv) := by
  have c : Elt E (fun x => (n x : AdjoinRoot (Q x))) :=
    (Elt.scalar E (Residue.ofNat h.count)).congr fun _ => map_natCast ..
  exact c.inv_unique e fun x => (mul_comm ..).trans (Z x).scale

theorem axis (h : Rotor E Z) (e : UnitOps E) (hl : l=2 ∨ l=3) (ck : Calc Γ k)
    (hn : ∀ x, n x=l^k x) :
    Tape h.book E (fun x => 40*k x) (fun x => (Z x).forwardMatrix.mulVec) ∧
    Tape h.book E (fun x => 40*k x+1) (fun x => (Z x).backwardMatrix.mulVec) := by
  have v : Tape h.book E (fun x => 40*k x) (fun x => (Z x).forwardMatrix.mulVec) :=
    Tape.power e hl h.root h.count h.small ck hn (fun _ => (Z _).periodic)
  let flip x : Equiv.Perm (Fin (n x)) :=
    ⟨(Z x).mirror,(Z x).mirror,(Z x).mirror_invol,(Z x).mirror_invol⟩
  refine ⟨v,(v.seq (Tape.move (s:=flip) h.mirror ((h.inv e).broadcast _))
    ((Calc.const 40).mul ck)).congr ?_⟩
  intro x a i
  change (Z x).inv * (Z x).forwardMatrix.mulVec a ((Z x).mirror i) = _
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,(Z x).inverse_entry,mul_assoc]

end Rotor

end BSV2.RAM.Gen
