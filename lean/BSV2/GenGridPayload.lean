import BSV2.GenGridMatching
import BSV2.GenGridScalar

/-! Generate each rectangular field of a live clock record or a
reference matching in the layout used by the physical scan. -/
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
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
variable {h : Atlas Γ U} {T : ∀ x i, Match (I x i)} {r F : A → ℕ}
  (cf : Calc Γ F) (sf : Short Γ.toFrame F)
  (hf : ∀ x j, Fintype.card (I x j)≤F x)

include cf sf hf

theorem Pairing.strip (v : h.Pairing T) :
    Strip Γ (fun x => m x*F x)
      (fun x a w => ∀ j, Grid.Clock.Read (U x j) (T x j) w (a+j.val*F x)) := by
  apply (h.scalar cf sf hf (fun x j => Grid.Clock.encoded (U x j) (T x j)) v).implies
  intro x a w hv j i
  rw [Nat.add_assoc]
  exact hv j i

theorem Visible.sources (v : h.Visible E n P) (cr : Calc Γ r) (hr : ∀ x, r x<n x) :
    Strip Γ (fun x => m x*F x)
      (fun x a w => ∀ j i, w (a+(j.val*F x+(U x j i).val))=
        (U x j ((P x j (r x)).src i)).val) := by
  apply h.scalar cf sf hf
  intro B Δ f t j cj i hi
  exact (v.atGroup t (j:=j) cj (.refl _) (cr.scope t) (fun _ => hr _) hi).source

theorem Visible.scales (v : h.Visible E n P) (cr : Calc Γ r) (hr : ∀ x, r x<n x) :
    Strip Γ (fun x => m x*F x*(Q x).natDegree)
      (fun x a w => ∀ j i, Raw w (a+(j.val*F x+(U x j i).val)*(Q x).natDegree)
        ((E.basis x).encode ((P x j (r x)).scale i))) := by
  apply h.cells cf sf hf E.degree E.small
    (fun x j i a w => Raw w a ((E.basis x).encode ((P x j (r x)).scale i)))
  intro B Δ f t j cj i hi
  exact (v.atGroup t (j:=j) cj (.refl _) (cr.scope t) (fun _ => hr _) hi).scale.raw

end Atlas

end BSV2.RAM.Gen
