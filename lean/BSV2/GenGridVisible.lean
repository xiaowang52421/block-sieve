import BSV2.GenGridAtlas

/-! Access the synchronized clock on a requested group. Its ordinal
is placed in a real argument slot of the calling generator. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas
variable (h : Atlas Γ U)

def Visible (h : Atlas Γ U) (E : Ext Γ Q) (n : A → ℕ)
    (P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)) :=
  Issued h.request (E.scope (Request.into Γ m)) (fun u => n u.1) (fun u => P u.1 u.2)

theorem Visible.atGroup {h : Atlas Γ U} (v : h.Visible E n P) (t : Link Γ Δ f)
    {j : ∀ y, Fin (m (f y))} (cj : Calc Δ (fun y => (j y).val)) :
    Issued (h.atAxis t (j:=j) cj) (E.scope t) (fun y => n (f y))
      (fun y => P (f y) (j y)) := by
  intro C Θ g u a ca ha i hi
  let k z := (j (g z)).val
  let w := Request.call (t.trans u) (j:=k) (fun z => (j (g z)).isLt)
  apply Entry.argument (cj.scope u)
  exact v w (ca.scope (Θ.more k)) ha (hi.scope (Θ.more k))

theorem openTape {R : ∀ x i, Endo (AdjoinRoot (Q x)) (I x i)}
    (w : Tape h.request (E.scope (Request.into Γ m)) (fun u => n u.1)
      (fun u => R u.1 u.2)) :
    ∃ P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i), h.Visible E n P ∧
      ∀ x i, Sync.run (P x i) (n x)=R x i := by
  obtain ⟨p,hp,e⟩ := w
  exact ⟨fun x i => p ⟨x,i⟩,hp,fun x i => e ⟨x,i⟩⟩

end Atlas

end BSV2.RAM.Gen
