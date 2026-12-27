import BSV2.GenGridVisible

/-! A uniformly accessible selection of axes and a clock interval. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync SparseCount
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {m n : A → ℕ} {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)} {b : ℕ} {Q : A → (ZMod b)[X]}
  {E : Ext Γ Q} {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}
  {d : B → ℕ}

/-- The selected original axis ordinal is computable whenever the new ordinal is. -/
def SelectsAxes (Δ : Scope B) (d m : B → ℕ)
    (sel : ∀ y, Fin (d y) → Fin (m y)) :=
  ∀ ⦃C : Type⦄ ⦃Θ : Scope C⦄ ⦃g : C → B⦄, Link Δ Θ g →
    ∀ ⦃i : ∀ z, Fin (d (g z))⦄, Calc Θ (fun z => (i z).val) →
      Calc Θ (fun z => (sel (g z) (i z)).val)

namespace Atlas
variable (h : Atlas Γ U) (t : Link Γ Δ f) (cd : Calc Δ d)
  (sd : Short Δ.toFrame d) (sel : ∀ y, Fin (d y) → Fin (m (f y)))
  (cs : SelectsAxes Δ d (fun y => m (f y)) sel)
include h t cd sd cs

theorem selected : Atlas Δ (I:=fun y i => I (f y) (sel y i))
    (fun y i => U (f y) (sel y i)) :=
  ⟨cd,sd,fun _ _ _ r i ci => h.arity (t.trans r) (j:=fun z => sel _ (i z)) (cs r ci)⟩

theorem Visible.selectedSlice (v : h.Visible E n P) {k n' : B → ℕ}
    (ck : Calc Δ k) (hk : ∀ y, k y+n' y ≤ n (f y)) :
    (h.selected t cd sd sel cs).Visible (E.scope t) n'
      (fun y i a => P (f y) (sel y i) (k y+a)) := by
  intro C Θ g u a ca ha i hi
  let r := (Request.into Δ d).trans u
  let j := fun z => (sel (g z).1 (g z).2).val
  have ci : Calc Θ (fun z => (g z).2.val) := (Request.index cd.wide).scope u
  have cj : Calc Θ j := cs r (i:=fun z => (g z).2) ci
  have ct : Calc Θ (fun z => k (g z).1 + a z) := (ck.scope r).add ca
  have ht (z) : k (g z).1 + a z < n (f (g z).1) :=
    (Nat.add_lt_add_left (ha z) _).trans_le (hk _)
  let w := Request.call ((t.trans (Request.into Δ d)).trans u)
    (j:=j) (fun z => (sel (g z).1 (g z).2).isLt)
  apply Entry.argument cj
  exact v w (ct.scope (Θ.more j)) ht (hi.scope (Θ.more j))

theorem Visible.selected (v : h.Visible E n P) :
    (h.selected t cd sd sel cs).Visible (E.scope t) (fun y => n (f y))
      (fun y i => P (f y) (sel y i)) := by
  simpa only [Nat.zero_add] using
    (Visible.selectedSlice h t cd sd sel cs v (k:=fun _ => 0) (.const 0)
      (fun _ => by simp only [Nat.zero_add, le_refl]))

end Atlas
end BSV2.RAM.Gen