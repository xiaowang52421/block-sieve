import BSV2.GenGridPayload

/-! Pack the source and coefficient fields of a monomial stage
and its matching stage into two consecutive physical descriptors. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
namespace Atlas
open Appendix.Product.Machine
open Appendix.Product.Machine.Scale.Compact.Chain
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {h : Atlas Γ U} {T : ∀ x i, Match (I x i)} {r F : A → ℕ}
  (cf : Calc Γ F) (sf : Short Γ.toFrame F)
  (hf : ∀ x j, Fintype.card (I x j)≤F x)

def Payload {G Z : ℕ} {Y : Fin G → Type} [∀ i, Fintype (Y i)]
    {q : (ZMod b)[X]} (W : PowerVec (ZMod b) (AdjoinRoot q) Z)
    (C : Radix.Letters Y) (L : ∀ i, Tick (AdjoinRoot q) (Y i)) (a F : ℕ) (w : Mem) :=
  (∀ j i, w (a+1+(j.val*F+(C j i).val))=(C j ((L j).src i)).val) ∧
  (∀ j i, Raw w (a+1+G*F+(j.val*F+(C j i).val)*Z) (W.encode ((L j).scale i))) ∧
  ∀ j, Grid.Clock.Read (C j) (L j).combine w (a+Factory.width G F Z+1+j.val*F)

include cf sf hf

theorem Visible.fields (v : h.Visible E n P) (cr : Calc Γ r) (hr : ∀ x, r x<n x) :
    Strip Γ (fun x => 2*Factory.width (m x) (F x) (Q x).natDegree)
      (fun x a w => Payload (E.basis x) (U x) (fun j => P x j (r x)) a (F x) w) := by
  have tag := Strip.pad (Γ:=Γ) (.const 1) (.const 1)
  have s := ((tag.append (v.sources cf sf hf cr hr)).append (v.scales cf sf hf cr hr))
  have g := Strip.pad ((h.count.mul cf).mul E.degree) ((h.short.mul sf).mul E.small)
  have l := (tag.append ((v.pairing cr hr).strip cf sf hf)).append g
  apply ((s.append l).cast (m:=fun x => 2*Factory.width (m x) (F x) (Q x).natDegree)
    (fun _ => (two_mul _).symm)).implies
  intro x a w z
  refine ⟨z.1.1.2,?_,z.2.1.2⟩
  rw [Nat.add_assoc a 1]
  exact z.1.2

end Atlas

end BSV2.RAM.Gen
