import BSV2.AppendixDraftCode

/-! Each validation of an operation is a finite loop nest over its
actual alphabet. No abstract decidability instance is a runtime step. -/
namespace BSV2.Appendix.Gen
open RAM Matrix
variable {K X : Type} [CommRing K] {s : X → Mem} {A : X → Type}
  [∀ x, Fintype (A x)]
  {l q : ℕ} {r : K ≃ Fin q} {a : ∀ x, A x ≃ Fin (Fintype.card (A x))}

theorem Given.keyed {p : ∀ x, Matrix (A x) (A x) K × (A x × A x → A x)}
    (hp : Given s (fun x => sparseCode r (a x)) p)
    (hn : Can s (fun x => Fintype.card (A x))) :
    Check s (fun x => Keyed (p x).1 (p x).2) := by
  have hd := Given.fst (c:=fun x => matrixCode r (a x))
    (d:=fun x => funCode (prodCode (a x) (a x)) (a x)) (p:=p) hp (hn.pow (hn.mul hn))
  have hk := Given.snd (c:=fun x => matrixCode r (a x))
    (d:=fun x => funCode (prodCode (a x) (a x)) (a x)) (p:=p) hp (hn.pow (hn.mul hn))
  unfold Keyed
  apply Check.forallCode hn a
  intro Y t f pf i hi
  apply Check.forallCode (hn.scope pf) (fun y => a (f y))
  intro Z u g pg j hj
  let h := pf.trans pg
  have h₁ := ((hd.scope h).entry (hn.scope h) (hi.scope pg) hj).equal (.const 0)
  have k₁ := (hk.scope h).atArg ((hi.scope pg).pair hj (hn.scope h)) (hn.scope h)
  apply Check.forallCode (hn.scope h) (fun z => a (f (g z)))
  intro U v m pm w hw
  apply Check.forallCode (hn.scope (h.trans pm)) (fun y => a (f (g (m y))))
  intro V w' d pd b hb
  let l := pm.trans pd
  have h' := h.trans l
  have h₂ := ((hd.scope h').entry (hn.scope h') (hw.scope pd) hb).equal (.const 0)
  have k₂ := (hk.scope h').atArg ((hw.scope pd).pair hb (hn.scope h')) (hn.scope h')
  exact (h₁.scope l).not.imp (h₂.not.imp (((k₁.scope l).equal k₂).imp
    ((((hi.scope pg).scope l).equal (hw.scope pd)).and ((hj.scope l).equal hb))))

variable [NeZero l]

theorem Given.inverse {p : ∀ x, (A x → Split (A x) l) × (Split (A x) l → A x)}
    (hp : Given s (fun x => permCode l (a x)) p)
    (hn : Can s (fun x => Fintype.card (A x))) :
    Check s (fun x => (∀ y, (p x).2 ((p x).1 y)=y) ∧ (∀ z, (p x).1 ((p x).2 z)=z)) := by
  let b := fun x => splitCode (A x) l
  have hm := hn.splitWidth l
  have hu := Given.fst (c:=fun x => funCode (a x) (b x))
    (d:=fun x => funCode (b x) (a x)) (p:=p) hp (hn.pow hm)
  have hv := Given.snd (c:=fun x => funCode (a x) (b x))
    (d:=fun x => funCode (b x) (a x)) (p:=p) hp (hn.pow hm)
  apply Check.and
  · apply Check.forallCode hn a
    intro Y t f q i hi
    exact ((hv.scope q).atArg ((hu.scope q).atArg hi (hm.scope q)) (hn.scope q)).equal hi
  · apply Check.forallCode hm b
    intro Y t f q i hi
    exact ((hu.scope q).atArg ((hv.scope q).atArg hi (hn.scope q)) (hm.scope q)).equal hi

variable [DecidableEq K] [∀ x, DecidableEq (A x)]

theorem Given.acceptedOp {u : ∀ x, Draft K (A x) l}
    (hu : Given s (fun x => rawCode (l:=l) r (a x)) u)
    (hn : Can s (fun x => Fintype.card (A x))) :
    Check s (fun x => (parseOp (u x)).isSome) := by
  refine Given.draft (v:=fun x => bit (parseOp (u x)).isSome) hu hn ?_ ?_ ?_
  · intro Y t f p z _ he
    exact (Can.const 1).congr fun y => by simp [he,parseOp]
  · intro Y t f p z hz he
    have h := hz.keyed (hn.scope p)
    exact Check.congr h (fun y => by rw [he,parseOp];split <;> simp_all)
  · intro Y t f p z hz he
    have h := hz.inverse (hn.scope p)
    exact Check.congr h (fun y => by rw [he,parseOp];split <;> simp_all)

end BSV2.Appendix.Gen
