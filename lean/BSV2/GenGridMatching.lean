import BSV2.GenGridVisible
import BSV2.GenTickRaw

/-! An accessible clock delivers the reference matching for a score
calculation, including a concrete code for unmatched letters. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {m n : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas
variable {h : Atlas Γ U} {T : ∀ x i, Match (I x i)} {r : A → ℕ}

def Pairing (h : Atlas Γ U) (T : ∀ x i, Match (I x i)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃j : ∀ y, Fin (m (f y))⦄ (cj : Calc Δ (fun y => (j y).val)),
      ∀ ⦃i : ∀ y, I (f y) (j y)⦄, (h.atAxis t (j:=j) cj).Known i →
        Calc Δ (fun y => Grid.Clock.encoded (U (f y) (j y)) (T (f y) (j y)) (i y))

theorem Visible.scope (v : h.Visible E n P) (t : Link Γ Δ f) :
    (h.scope t).Visible (E.scope t) (fun y => n (f y)) (fun y => P (f y)) := by
  let u := Request.into Δ (fun y => m (f y))
  exact v.atGroup (t.trans u) (j:=fun z => z.2) (Request.index (h.scope t).count.wide)

theorem Visible.pairing (v : h.Visible E n P) (cr : Calc Γ r) (hr : ∀ x, r x<n x) :
    h.Pairing (fun x j => (P x j (r x)).combine) := by
  intro B Δ f t j cj i hi
  have k := v.atGroup t (j:=j) cj
  have z := k (.refl _) (cr.scope t) (fun _ => hr _) hi
  exact z.link.encoded (T:=fun y => (P (f y) (j y) (r (f y))).combine) (i:=i)

theorem Pairing.scope (v : h.Pairing T) (t : Link Γ Δ f) :
    (h.scope t).Pairing (fun y => T (f y)) :=
  fun _ _ _ u j cj i hi => v (t.trans u) (j:=j) cj (i:=i) hi

end Atlas

end BSV2.RAM.Gen
