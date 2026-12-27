import BSV2.GenGroupTape

/-! A uniformly numbered product grid. A group ordinal fetches
its arity and numbering without inspecting the full grid. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

structure Atlas (Γ : Scope A) {m : A → ℕ} {I : ∀ x, Fin (m x) → Type}
    [∀ x i, Fintype (I x i)] (U : ∀ x, Radix.Letters (I x)) : Prop where
  count : Calc Γ m
  short : Short Γ.toFrame m
  arity : ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, Link Γ Δ f →
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄, Calc Δ (fun y => (j y).val) →
      Calc Δ (fun y => Fintype.card (I (f y) (j y))) ∧
        Short Δ.toFrame (fun y => Fintype.card (I (f y) (j y)))

namespace Atlas
variable (h : Atlas Γ U)

include h in
theorem scope (t : Link Γ Δ f) :
    Atlas Δ (I:=fun y => I (f y)) (m:=fun y => m (f y)) (fun y => U (f y)) :=
  ⟨h.count.scope t,t.short h.short,fun _ _ _ r j cj => h.arity (t.trans r) (j:=j) cj⟩

def atAxis (t : Link Γ Δ f) {j : ∀ y, Fin (m (f y))} (cj : Calc Δ (fun y => (j y).val)) :
    Book Δ (fun y => I (f y) (j y)) :=
  ⟨_,fun y => U (f y) (j y),(h.arity t (j:=j) cj).1,(h.arity t (j:=j) cj).2⟩

def request : Book (Request.env Γ m) (fun u => I u.1 u.2) :=
  h.atAxis (Request.into Γ m) (j:=Sigma.snd) (Request.index h.count.wide)

end Atlas

end BSV2.RAM.Gen
