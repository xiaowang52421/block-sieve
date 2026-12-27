import BSV2.GenGridCells

/-! Write the arity directory or a rectangular field of scalar
letter values. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas

theorem directory (h : Atlas Γ U) : Strip Γ m (fun x a w =>
    ∀ j, w (a+j.val) = Fintype.card (I x j)) := by
  let R x (j : Fin (m x)) a (w : Mem) := w a=Fintype.card (I x j)
  have e := Strip.many (Book.fin h.count h.short) (Calc.const 1) (Bound.const 1) R
    (fun _ _ _ t j hj => Strip.one (h.arity t (j:=j) hj).1)
  apply (e.cast (m:=m) (fun _ => Nat.mul_one _)).implies
  intro x a w hw j
  have z := hw j
  rw [Nat.mul_one] at z
  exact z

theorem scalar (h : Atlas Γ U) {F : A → ℕ}
    (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x j, Fintype.card (I x j)≤F x)
    (R : ∀ x j, I x j → ℕ)
    (payload : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val)),
        ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
          Calc Δ (fun y => R (f y) (j y) (i y))) :
    Strip Γ (fun x => m x*F x)
      (fun x a w => ∀ j i, w (a+(j.val*F x+(U x j i).val))=R x j i) := by
  have z := h.cells cf sf hf (.const 1) (.const 1)
    (fun x j i a w => w a=R x j i)
    (fun _ _ _ t j cj i hi => Strip.one (payload t (j:=j) cj (i:=i) hi))
  simpa only [Nat.mul_one] using z

end Atlas

end BSV2.RAM.Gen
