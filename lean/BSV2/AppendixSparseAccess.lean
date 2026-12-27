import BSV2.AppendixWordJump

/-! Access to the encoded matrix and the support key. The widths of
the two tables are saturated at one more than the supplied code. -/
namespace BSV2.Appendix.Gen.Emit
open Matrix
variable {X K : Type} {Γ : Frame X} {A : X → Type} {m : X → ℕ}
  {e : ∀ x, A x ≃ Fin (m x)} {q : ℕ} {r : K ≃ Fin q}

namespace Coded

theorem entry {D : ∀ x, Matrix (A x) (A x) K} {i j : ∀ x, A x}
    (hd : Coded Γ (fun x => matrixCode r (e x)) D) (hm : Brief Γ m)
    (hi : Coded Γ e i) (hj : Coded Γ e j) :
    Scalar Γ r (fun x => D x (i x) (j x)) := by
  have h : Coded Γ (fun x => funCode (e x) (funCode (e x) r)) (fun x => Matrix.of.symm (D x)) :=
    hd
  have hz := h.num.add (.const 1)
  have hb := (hz.clip (.const q)).pow hm hz
  have ht := h.atArgClip hi hm.short hb hz (fun _ => Nat.lt_succ_self _)
  exact ht.atArg hj hm.short (.const q)

theorem sparsePair {p : ∀ x, Matrix (A x) (A x) K × (A x × A x → A x)}
    (hp : Coded Γ (fun x => sparseCode r (e x)) p) (hm : Brief Γ m) :
    Coded Γ (fun x => matrixCode r (e x)) (fun x => (p x).1) ∧
    Coded Γ (fun x => funCode (prodCode (e x) (e x)) (e x)) (fun x => (p x).2) := by
  have hz := hp.num.add (.const 1)
  have hb := (hz.clip hm.num).pow (hm.mul hm) hz
  exact ⟨Coded.fstClip (c:=fun x => matrixCode r (e x))
    (d:=fun x => funCode (prodCode (e x) (e x)) (e x)) (p:=p)
    hp hb (fun _ => Nat.lt_succ_self _),
    Coded.sndClip (c:=fun x => matrixCode r (e x))
    (d:=fun x => funCode (prodCode (e x) (e x)) (e x)) (p:=p)
    hp hb (fun _ => Nat.lt_succ_self _)⟩

variable [CommRing K] [DecidableEq K] [∀ x, DecidableEq (A x)] {P : ∀ x, Sparse K (A x)}
  {i : ∀ x, A x}

theorem decode (hp : Coded Γ (fun x => sparseCode r (e x)) (fun x => (P x).val))
    (hm : Brief Γ m) (hi : Coded Γ e i) :
    Coded Γ (fun x => prodCode (e x) (e x)) (fun x => decodeKey (e x) (P x) (i x)) := by
  obtain ⟨hd,hk⟩ := hp.sparsePair hm
  refine Coded.getD (Coded.top (hm.mul hm) (fun x => active (P x) (i x))
    (fun _ => topScan_spec ..) ?_) (hi.pair hi hm.num)
  intro Y Δ f p a ha
  have h := hm.scope p
  have ht := (hk.scope p).atArg ha (h.mul h).short h.num
  have hv := (hd.scope p).entry h (Coded.fst ha h.num) (Coded.snd ha h.num)
  exact (ht.equal (hi.scope p)).and (hv.equal (.const 0)).not

theorem sparseWeight (hp : Coded Γ (fun x => sparseCode r (e x)) (fun x => (P x).val))
    (hm : Brief Γ m) (hi : Coded Γ e i) :
    Scalar Γ r (fun x => Gen.sparseWeight (e x) (P x) (i x)) := by
  obtain ⟨hd,hk⟩ := hp.sparsePair hm
  have ha := hp.decode hm hi
  have ht := hk.atArg ha (hm.mul hm).short hm.num
  have hv := hd.entry hm (ha.fst hm.num) (ha.snd hm.num)
  exact Scalar.choose (ht.equal hi) hv (.const 0)

end Coded
end BSV2.Appendix.Gen.Emit
