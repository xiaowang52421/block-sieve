import BSV2.GenGridVisible
import BSV2.GenStripMany

/-! Write one fixed-length entry per live letter. Every group has
the same pitch, and unused positions need no generator call. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas

theorem cells (h : Atlas Γ U) {F : A → ℕ}
    (cf : Calc Γ F) (sf : Short Γ.toFrame F)
    (hf : ∀ x j, Fintype.card (I x j)≤F x) (cn : Calc Γ n) (sn : Short Γ.toFrame n)
    (R : ∀ x j, I x j → ℕ → Mem → Prop)
    (payload : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
      ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val)),
        ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
          Strip Δ (fun y => n (f y)) (fun y => R (f y) (j y) (i y))) :
    Strip Γ (fun x => m x*F x*n x)
      (fun x a w => ∀ j i, R x j i (a+(j.val*F x+(U x j i).val)*n x) w) := by
  let V := Book.fin h.count h.short
  let T x j a w := ∀ i, R x j i (a+(U x j i).val*n x) w
  have hw : Strip Γ (fun x => m x*(F x*n x))
      (fun x a w => ∀ j, T x j (a+j.val*(F x*n x)) w) := by
    apply Strip.many V (cf.mul cn) (sf.mul sn) T
    intro B Δ f t j cj
    let D := h.atAxis t (j:=j) cj
    apply Strip.widen (n:=fun y => D.size y*n (f y)) _ (D.count.mul (cn.scope t))
      ((cf.mul cn).scope t) (t.short (sf.mul sn)) (fun y => Nat.mul_le_mul_right _ (hf _ _))
    apply Strip.many D (cn.scope t) (t.short sn) (fun y => R (f y) (j y))
    intro C Θ g u i hi
    exact payload (t.trans u) (j:=fun z => j (g z)) (cj.calc.scope u) hi
  apply (hw.cast (m:=fun x => m x*F x*n x) (fun _ => (Nat.mul_assoc ..).symm)).implies
  intro x a w e j i
  rw [Nat.add_mul,Nat.mul_assoc,← Nat.add_assoc]
  exact e j i

end Atlas

end BSV2.RAM.Gen
