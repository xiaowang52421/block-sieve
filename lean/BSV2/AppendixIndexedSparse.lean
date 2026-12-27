import BSV2.AppendixSparseAccess

/-! Sparse tensor powers give one gate per key word. Each gate query
uses scans on individual letters and suffix loops only. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X K : Type} {Γ : Frame X} {A : X → Type} {m k : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)} {q : ℕ} {r : K ≃ Fin q}

theorem Pointer.link {a : ∀ x, Option (A x)}
    (ha : Coded Γ (fun x => optCode (e x)) a) (hm : Quick Γ m) :
    Pointer Γ e (fun x => pointer (e x) (a x)) := by
  refine (hm.add ha.num).congr ?_
  intro x
  dsimp only
  cases a x with
  | none => rfl
  | some i =>
    change m x + ((e x i).val+1) = m x+1+(e x i).val
    omega

variable [CommRing K] [Fintype K] [DecidableEq K]
  [∀ x, DecidableEq (A x)] {P : ∀ x, Sparse K (A x)}

theorem Indexed.sparse (hp : Coded Γ (fun x => sparseCode r (e x)) (fun x => (P x).val))
    (hm : Brief Γ m) (hk : Brief Γ k) (hw : Wide Γ (fun x => m x ^ k x)) :
    Indexed Γ r (fun x => wordCode (e x) (k x)) (fun x => wordCode (e x) (k x))
      (fun x => sparseDAG (e x) (P x) (k x)) := by
  let g := fun x i => (decodeKey (e x) (P x) i).1
  let h := fun x i => (decodeKey (e x) (P x) i).2
  let j := fun x => scan (e x) (g x)
  have hg : Wire Γ e e g := fun _ _ _ t _ a =>
    ((hp.scope t).decode (hm.scope t) a).fst (hm.num.scope t)
  have hh : Wire Γ e e h := fun _ _ _ t _ a =>
    ((hp.scope t).decode (hm.scope t) a).snd (hm.num.scope t)
  have hs := hg.prevWord hm j hk hw
  have hl := hg.lastWord hm j hk hw
  have ht := hh.columns hk hm.num hm.num hw
  have hn := hm.num.power hk hw
  refine ⟨hn,hn,hn,?_,fun _ _ _ t _ a => Pointer.link (hl t a) (hn.scope t)⟩
  intro Y Δ f t i hi
  let a := fun y => (wordCode (e (f y)) (k (f y))).symm (i y)
  have ha : Coded Δ (fun y => wordCode (e (f y)) (k (f y))) a :=
    hi.congr (fun y => congrArg Fin.val ((wordCode (e (f y)) (k (f y))).apply_symm_apply (i y)).symm)
  refine ⟨?_,.const 1,Pointer.input (ht t ha),Pointer.link (hs t ha) (hn.scope t)⟩
  refine Scalar.prod (hk.scope t) (fun _ => Equiv.refl _)
    (fun y i => sparseWeight (e (f y)) (P (f y)) (a y i)) ?_
  intro Z Ξ b z l hL
  let w := t.trans z
  exact (hp.scope w).sparseWeight (hm.scope w)
    ((ha.scope z).letter (hk.scope w) (hm.num.scope w) (i:=l) hL)

end BSV2.Appendix.Gen.Emit
