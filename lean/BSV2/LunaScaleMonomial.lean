import BSV2.GenGridNumber
import BSV2.GenLookup
import BSV2.Synchronize

/-! A clocked layer can be read in either direction on each short axis. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Sync SparseCount
variable {A : Type} {Γ : Scope A} {m n r : A → ℕ}
  {I : ∀ x, Fin (m x) → Type} [∀ x i, Fintype (I x i)]
  {U : ∀ x, Radix.Letters (I x)}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {P : ∀ x i, ℕ → Tick (AdjoinRoot (Q x)) (I x i)}

namespace Atlas
variable {h : Atlas Γ U} {Y : ∀ x, SparseCount.Address (I x)}

theorem Visible.monoPoint (v : h.Visible E n P) (y : h.Point Y)
    (cr : Calc Γ r) (hr : ∀ x, r x < n x) :
    h.Point (fun x => (Tensor.Mono.parallel (fun i => (P x i (r x)).asMono)).perm (Y x)) := by
  intro B Δ f t j cj
  let D := h.atAxis t (j:=j) cj
  have hs : D.Sends D (fun z => (P (f z) (j z) (r (f z))).src) := by
    intro C Θ g u i hi
    exact ((v.atGroup t (j:=j) cj) u ((cr.scope t).scope u)
      (fun z => hr _) hi).source
  exact (hs.symm (r:=fun z => (P (f z) (j z) (r (f z))).src)
    (.refl Δ) (y t (j:=j) cj))

theorem Visible.scaleAt (v : h.Visible E n P) (cr : Calc Γ r) (hr : ∀ x, r x < n x)
    {B : Type} {Δ : Scope B} {f : B → A} (t : Link Γ Δ f)
    {j : ∀ y, Fin (m (f y))} (cj : Calc Δ (fun y => (j y).val))
    {i : ∀ y, I (f y) (j y)} (hi : (h.atAxis t (j:=j) cj).Known i) :
    Elt (E.scope t) (fun y => (P (f y) (j y) (r (f y))).scale (i y)) :=
  ((v.atGroup t (j:=j) cj) (.refl Δ) (cr.scope t) (fun y => hr (f y)) hi).scale

end Atlas
end BSV2.RAM.Gen
