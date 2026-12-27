import BSV2.AppendixPage

/-! The page reader and writer agree at every cell. In particular
the output pointers are read after the actual gate interval. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X K : Type} {Γ : Frame X} {A B : X → Type} {p u t span R : X → ℕ}
  {c : ∀ x, A x ≃ Fin (p x)} {e : ∀ x, B x ≃ Fin (u x)}
  {q : ℕ} {r : K ≃ Fin q} {P : ∀ x, DAG K (A x) (B x)}

theorem Fields.field {g : ∀ x, Gate K (A x ⊕ ℕ)} {j : X → ℕ}
    (h : Fields Γ r c g) (hj : Quick Γ j) :
    Quick Γ (fun x => Emit.field r (c x) (g x) (j x)) :=
  (hj.equal (.const 0)).choose h.a.num
    ((hj.equal (.const 1)).choose h.b.num
      ((hj.equal (.const 2)).choose h.left.num h.right.num))

theorem Indexed.datum {i : X → ℕ} (h : Indexed Γ r c e P)
    (hs : Quick Γ span) (hi : Quick Γ i) :
    Quick Γ (fun x => Emit.datum r (c x) (e x) (P x) (span x) (i x)) := by
  have hn := (Quick.const 4).mul h.count
  apply (hi.less hn).casesOn
  · intro Y Δ f a he
    let j := fun y => (⟨i (f y)/4,by have := he y;omega⟩ : Fin (P (f y)).count)
    have hg := h.gate a (i:=j) ((hi.scope a).div (.const 4))
    exact (hg.field ((hi.scope a).mod (.const 4))).congr
      (fun y => by simp only [Emit.datum,dite_eq_left (he y),j])
  · intro Y Δ f a he
    have hv := (hi.sub hn).scope a
    apply (hv.less (h.outputs.scope a)).casesOn
    · intro Z Ξ g b hv'
      let o := fun z => (e (f (g z))).symm ⟨_,hv' z⟩
      have ho : Coded Ξ (fun z => e (f (g z))) o :=
        (hv.scope b).congr (fun _ => by simp only [o,Equiv.apply_symm_apply])
      exact (h.output (a.trans b) ho).num.congr
        (fun z => by simp only [Emit.datum,dite_eq_right (he _),dite_eq_left (hv' z),
          Function.comp_apply,o])
    · intro Z Ξ g b hv'
      exact (((hi.equal hs).choose h.count (.const 0)).scope (a.trans b)).congr
        (fun z => by simp only [Emit.datum,dite_eq_right (he _),dite_eq_right (hv' z),
          Function.comp_apply])

theorem Stored.indexed (h : ∀ x, Stored r (c x) (e x) (P x) (Γ.mem x) (t x) (span x))
    (hp : Quick Γ p) (hu : Quick Γ u) (ht : Quick Γ t) (hs : Quick Γ span)
    (hv : ∀ x, (P x).Safe) :
    Indexed Γ r c e P := by
  have hn := (ht.add hs).read (b:=fun x => (P x).count) (fun x => (h x).count)
    (hs.wide.mono (fun x => by have := (h x).fit;omega))
  have hb := ((hp.wide.add (.const 1)).add hn.wide)
  have hz := (Quick.const 4).mul hn
  refine ⟨hp,hu,hn,?_,?_⟩
  · intro Y Δ f a i hi
    have ha := (ht.scope a).add ((Quick.const 4).mul hi)
    have hm (y : Y) (j : ℕ) (hj : j<4) :
        Δ.mem y (t (f y)+4*(i y).val+j) = field r (c (f y)) ((P (f y)).gate (i y)) j := by
      rw [a.memory];exact (h (f y)).gate _ _ hj
    have hw (z : ∀ y, Ref (A (f y))) (he : ∀ y, Before (i y).val (z y)) :
        Wide Δ (fun y => Tape.offset (c (f y)) (z y)) :=
      (a.wide hb).mono (fun y => (Tape.offset_lt _ (DAG.before_mono
        (he y) (i y).isLt.le)).le)
    constructor
    · unfold Scalar Coded
      exact (ha.add (.const 0)).read (fun y => hm y 0 (by decide))
        ((Bound.const q).mono (fun _ => Fin.isLt _ |>.le))
    · unfold Scalar Coded
      exact (ha.add (.const 1)).read (fun y => hm y 1 (by decide))
        ((Bound.const q).mono (fun _ => Fin.isLt _ |>.le))
    · exact (ha.add (.const 2)).read (fun y => hm y 2 (by decide))
        (hw _ (fun y => ((hv (f y)).1 (i y)).1))
    · exact (ha.add (.const 3)).read (fun y => hm y 3 (by decide))
        (hw _ (fun y => ((hv (f y)).1 (i y)).2))
  · intro Y Δ f a i hi
    refine (((ht.add hz).scope a).add hi.num).read (fun y => ?_)
      ((a.wide hb).mono (fun y => (Tape.offset_lt _ ((hv (f y)).2 (i y))).le))
    rw [a.memory];exact (h (f y)).output (i y)

end BSV2.Appendix.Gen.Emit
