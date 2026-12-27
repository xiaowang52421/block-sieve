import BSV2.AppendixIndexedChain

/-!
The scatter enumeration uses the first letter as most significant.
Reversing the indices gives exactly the little-endian finite-function
code, so constructing and inspecting letters both use short loops.
-/
namespace BSV2.Appendix.Gen.Emit
open Finset
variable {I X Y : Type} {n k : ℕ}

theorem word_val (s : I ≃ Fin n) (x : Columns k I) :
    (wordCode s k x).val = ∑ i, (s (x i)).val * n^i.rev.val := by
  induction k with
  | zero => simp [wordCode,noLetters]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    change (wordCode s k (Fin.tail x)).val + n^k * (s (x 0)).val = _
    rw [ih,add_comm,mul_comm]
    simp only [Fin.val_rev,Fin.val_zero,Fin.val_succ,Nat.add_sub_add_right,Nat.sub_zero,Fin.tail]

theorem word_rev (s : I ≃ Fin n) (x : Columns k I) :
    (wordCode s k x).val =
      (funCode (Equiv.refl _) s (fun i => x i.rev)).val := by
  rw [word_val,funCode,Equiv.trans_apply,finFunctionFinEquiv_apply]
  rw [← Equiv.sum_comp Fin.revPerm
    (fun i => (s (x i)).val * n^i.rev.val)]
  simp [Equiv.arrowCongr_apply]

variable {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {A : X → Type}
  {m d : X → ℕ} {e : ∀ x, A x ≃ Fin (m x)}

namespace Brief

theorem fin (h : Brief Γ d) {i : ∀ x, Fin (d x)} (hi : Quick Γ (fun x => (i x).val)) :
    Brief Γ (fun x => (i x).val) :=
  ⟨hi,h.short.mono (fun x => (i x).isLt.le)⟩

theorem rev (h : Brief Γ d) {i : ∀ x, Fin (d x)} (hi : Quick Γ (fun x => (i x).val)) :
    Quick Γ (fun x => (i x).rev.val) :=
  h.num.sub (hi.add (.const 1))

end Brief

namespace Coded
variable {u : ∀ x, Columns (d x) (A x)}

theorem reverse (hu : Coded Γ (fun x => wordCode (e x) (d x)) u) :
    Coded Γ (fun x => funCode (Equiv.refl _) (e x)) (fun x i => u x i.rev) :=
  hu.num.congr (fun _ => word_rev ..)

theorem letter (hu : Coded Γ (fun x => wordCode (e x) (d x)) u)
    (hd : Brief Γ d) (hm : Quick Γ m)
    {i : ∀ x, Fin (d x)} (hi : Quick Γ (fun x => (i x).val)) :
    Coded Γ e (fun x => u x (i x)) :=
  (hu.reverse.atArg (a:=fun x => (i x).rev) (hd.rev hi) hd.short hm).congr
    (fun _ => by rw [Fin.rev_rev])

theorem word (hd : Brief Γ d) (hm : Quick Γ m) (hw : Wide Γ (fun x => m x^d x))
    (u : ∀ x, Columns (d x) (A x))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, Fin (d (f y))}, Quick Δ (fun y => (i y).val) →
        Coded Δ (fun y => e (f y)) (fun y => u (f y) (i y))) :
    Coded Γ (fun x => wordCode (e x) (d x)) u := by
  have hv := Coded.build (c:=fun _ => Equiv.refl _) (d:=e) hd hm hw
    (fun x i => u x i.rev) (fun {_ _ _} p {i} hi =>
      step p (i:=fun y => (i y).rev) ((hd.scope p).rev (i:=i) hi))
  exact hv.num.congr (fun _ => (word_rev ..).symm)

end Coded

theorem Wire.columns {B : X → Type} {h : X → ℕ} {a : ∀ x, B x ≃ Fin (h x)}
    {g : ∀ x, A x → B x} (hg : Wire Γ e a g) (hd : Brief Γ d)
    (hm : Quick Γ m) (hh : Quick Γ h) (hw : Wide Γ (fun x => h x^d x)) :
    Wire Γ (fun x => wordCode (e x) (d x)) (fun x => wordCode (a x) (d x))
      (fun x => pointwise (g x) (d x)) := by
  intro Y Δ f p i hi
  refine Coded.word (hd.scope p) (hh.scope p) (p.wide hw) _ ?_
  intro Z Ξ j q k hk
  let w := p.trans q
  exact hg w ((Coded.scope hi q).letter (hd.scope w) (hm.scope w) (i:=k) hk)

end BSV2.Appendix.Gen.Emit
