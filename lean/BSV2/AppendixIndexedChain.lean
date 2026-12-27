import BSV2.AppendixIndexed

/-! Closure of efficient queries under all the fixed DAG combinators. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {K X : Type} {Γ : Frame X}
  {I J O : X → Type} {p q u : X → ℕ} {c : ∀ x, I x ≃ Fin (p x)}
  {d : ∀ x, J x ≃ Fin (q x)} {e : ∀ x, O x ≃ Fin (u x)}
  {b : ℕ} {r : K ≃ Fin b}

theorem Coded.inl {i : ∀ x, I x} (hi : Coded Γ c i) (d : ∀ x, J x ≃ Fin (q x)) :
    Coded Γ (fun x => sumCode (c x) (d x)) (fun x => Sum.inl (i x)) := hi.num

theorem Coded.inr {i : ∀ x, J x} (hi : Coded Γ d i) (c : ∀ x, I x ≃ Fin (p x))
    (hp : Quick Γ p) :
    Coded Γ (fun x => sumCode (c x) (d x)) (fun x => Sum.inr (i x)) := hp.add hi.num

theorem Coded.some {i : ∀ x, I x} (hi : Coded Γ c i) :
    Coded Γ (fun x => optCode (c x)) (fun x => Option.some (i x)) := hi.num.add (.const 1)

theorem Coded.unpair {i : ∀ x, Fin (p x*q x)} (hi : Quick Γ (fun x => (i x).val))
    (hq : Quick Γ q) :
    Quick Γ (fun x => (finProdFinEquiv.symm (i x)).1.val) ∧
      Quick Γ (fun x => (finProdFinEquiv.symm (i x)).2.val) :=
  ⟨hi.div hq,hi.mod hq⟩

theorem Wire.identity (c : ∀ x, I x ≃ Fin (p x)) : Wire Γ c c (fun _ => id) :=
  fun _ _ _ _ _ hi => hi

theorem dag_reroute {I J : Type} (s : I → Option J) :
    DAG.reroute s = DAG.offset (fun i => (s i).map Sum.inl) 0 := by
  funext a
  rcases a with _|_
  · rfl
  · simp [DAG.reroute,DAG.offset]

theorem dag_localize {A I : Type} (a : A) (n : ℕ) :
    DAG.localize (I:=I) a n = DAG.offset (fun i => some (.inl (a,i))) n := rfl

namespace Indexed
variable {P : ∀ x, DAG K (I x) (O x)}

theorem wire {s : ∀ x, O x → Option (I x)} (hp : Quick Γ p) (hu : Quick Γ u)
    (hs : Wire Γ e (fun x => optCode (c x)) s) :
    Indexed Γ r c e (fun x => DAG.wire (s x)) := by
  refine ⟨hp,hu,.const 0,?_,hs.route hp⟩
  intro Y Δ f t i hi
  constructor
  · unfold Scalar Coded
    exact (Quick.const 0).congr (fun y => Fin.elim0 (i y))
  · unfold Scalar Coded
    exact (Quick.const 0).congr (fun y => Fin.elim0 (i y))
  · exact (Quick.const 0).congr (fun y => Fin.elim0 (i y))
  · exact (Quick.const 0).congr (fun y => Fin.elim0 (i y))

theorem post {s : ∀ x, J x → O x} (h : Indexed Γ r c e P)
    (hq : Quick Γ q) (hs : Wire Γ d e s) :
    Indexed Γ r c d (fun x => (P x).post (s x)) :=
  ⟨h.inputs,hq,h.count,h.gate,fun _ _ _ t _ hi => h.output t (hs t hi)⟩

theorem pre {s : ∀ x, I x → Option (J x)} (h : Indexed Γ r c e P)
    (hq : Quick Γ q) (hs : Wire Γ c (fun x => optCode (d x)) s) :
    Indexed Γ r d e (fun x => (P x).pre (s x)) := by
  refine ⟨hq,h.outputs,h.count,?_,?_⟩
  · intro Y Δ f t i hi
    exact ((h.gate t (i:=i) hi).offset (h.inputs.scope t) (hq.scope t)
      ((hs.route hq).scope t) (.const 0)).congr (fun _ => by simp only [DAG.pre,dag_reroute])
  · intro Y Δ f t i hi
    exact ((h.output t hi).offset (h.inputs.scope t) (hq.scope t)
      ((hs.route hq).scope t) (.const 0)).congr (fun _ => by simp only [DAG.pre,dag_reroute])

theorem input {s : ∀ x, I x → J x} (h : Indexed Γ r c e P)
    (hq : Quick Γ q) (hs : Wire Γ c d s) :
    Indexed Γ r d e (fun x => (P x).pre (some ∘ s x)) := h.pre hq hs.some

theorem retain {s : ∀ x, J x → Option (I x)} (h : Indexed Γ r c e P)
    (hq : Quick Γ q) (hs : Wire Γ d (fun x => optCode (c x)) s) :
    Indexed Γ r c (fun x => sumCode (d x) (e x)) (fun x => (P x).retain (s x)) := by
  refine ⟨h.inputs,hq.add h.outputs,h.count,h.gate,?_⟩
  intro Y Δ f t i hi
  unfold Pointer
  apply Coded.splitSum hi (hq.scope t)
  · intro Z Ξ g w a ha he
    exact ((hs.route h.inputs) (t.trans w) ha).num.congr
      (fun _ => by simp only [he,Function.comp_apply,DAG.retain,Sum.elim_inl])
  · intro Z Ξ g w a ha he
    exact (h.output (t.trans w) ha).num.congr
      (fun _ => by simp only [he,Function.comp_apply,DAG.retain,Sum.elim_inr])

theorem seq {P : ∀ x, DAG K (I x) (J x)} {Q : ∀ x, DAG K (J x) (O x)}
    (h : Indexed Γ r c d P) (k : Indexed Γ r d e Q) :
    Indexed Γ r c e (fun x => (P x).seq (Q x)) := by
  refine ⟨h.inputs,k.outputs,h.count.add k.count,?_,?_⟩
  · intro Y Δ f t i hi
    apply Fields.cases (hi.less (h.count.scope t))
    · intro Z Ξ g w he
      exact (h.gate (t.trans w) (i:=fun z => ⟨(i (g z)).val,he z⟩)
        (hi.scope w)).congr (fun z => by simp only [DAG.seq,Function.comp_apply,dite_eq_left (he z)])
    · intro Z Ξ g w he
      let j := fun z => (i (g z)).val-(P (f (g z))).count
      have hj (z) : j z < (Q (f (g z))).count := by
        have hv : (i (g z)).val < (P (f (g z))).count+(Q (f (g z))).count := (i (g z)).isLt
        have hm := he z
        dsimp [j];omega
      let l := t.trans w
      have hd := k.gate l (i:=fun z => ⟨j z,hj z⟩)
        ((hi.scope w).sub (h.count.scope l))
      refine (hd.offset (k.inputs.scope l) (h.inputs.scope l) (h.output.scope l)
        (h.count.scope l)).congr ?_
      exact fun z => by simp only [DAG.seq,Function.comp_apply,dite_eq_right (he z),j]
  · intro Y Δ f t i hi
    exact (k.output t hi).offset (k.inputs.scope t) (h.inputs.scope t)
      (h.output.scope t) (h.count.scope t)

theorem tile (h : Indexed Γ r c e P) (d : ∀ x, J x ≃ Fin (q x)) (hq : Quick Γ q) :
    Indexed Γ r (fun x => prodCode (d x) (c x)) (fun x => prodCode (d x) (e x))
      (fun x => (P x).tile (d x)) := by
  have hb := hq.mul h.inputs
  refine ⟨hb,hq.mul h.outputs,hq.mul h.count,?_,?_⟩
  · intro Y Δ f t i hi
    have hj := Coded.unpair (p:=fun y => q (f y)) (i:=i) hi (h.count.scope t)
    have hk := h.gate t (i:=fun y => (finProdFinEquiv.symm (i y)).2) hj.2
    have ha : Coded Δ (fun y => d (f y))
        (fun y => (d (f y)).symm (finProdFinEquiv.symm (i y)).1) :=
      hj.1.congr (fun _ => by rw [Equiv.apply_symm_apply])
    refine hk.offset (h.inputs.scope t) (hb.scope t) ?_ ((h.count.scope t).mul hj.1)
    exact fun _ _ _ w _ hz => Pointer.input ((ha.scope w).pair hz (h.inputs.scope (t.trans w)))
  · intro Y Δ f t i hi
    have ha := Coded.fst hi (h.outputs.scope t)
    have hk := h.output t (Coded.snd hi (h.outputs.scope t))
    refine hk.offset (h.inputs.scope t) (hb.scope t) ?_ ((h.count.scope t).mul ha.num)
    exact fun _ _ _ w _ hz => Pointer.input ((ha.scope w).pair hz (h.inputs.scope (t.trans w)))

end Indexed
end BSV2.Appendix.Gen.Emit
