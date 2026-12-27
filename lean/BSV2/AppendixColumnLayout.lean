import BSV2.AppendixTrailQueries

/-! Flattening a rectangle into the digit plane, in both directions. -/
namespace BSV2.Appendix.Gen.Emit
variable {X : Type} {Γ : Frame X} {l : ℕ} [NeZero l] {d k : X → ℕ}

theorem Brief.cards (hd : Brief Γ (fun x => l^d x)) :
    Brief Γ (fun x => Fintype.card (Plane l (d x))) :=
  hd.congr (fun _ => (plane_card ..).symm)

theorem cards_wide (hw : Wide Γ (fun x => l^(d x*k x))) :
    Wide Γ (fun x => Fintype.card (Plane l (d x))^k x) :=
  hw.congr (fun _ => by rw [plane_card,pow_mul])

theorem Layout.columns (hd : Brief Γ d) (hk : Brief Γ k)
    (hm : Brief Γ (fun x => l^d x)) (hw : Wide Γ (fun x => l^(d x*k x))) :
    Layout Γ (fun x => planeOrder l (d x*k x))
      (fun x => wordCode (alphabet l (d x)) (k x))
      (fun x => columnsOrder l (d x) (k x)) := by
  have hz := hd.mul hk
  constructor
  · intro Y Δ f t a ha
    apply Coded.word (hk.scope t) (hm.cards.num.scope t) (t.wide (cards_wide hw))
    intro Z Ξ g p i hi
    let b := t.trans p
    refine Coded.plane (hd.scope b) (b.wide hm.num.wide)
      (fun z => columnsOrder l (d (f (g z))) (k (f (g z))) (a (g z)) (i z)) ?_
    intro U Θ j u h hh
    let v := b.trans u
    exact (Coded.scope ha (p.trans u)).digit (hz.scope v) (i:=fun y =>
      ⟨(finProdFinEquiv (i (j y),h y)).val,(finProdFinEquiv (i (j y),h y)).isLt.trans_eq (mul_comm ..)⟩) (hh.add ((hd.num.scope v).mul (hi.scope u)))
  · intro Y Δ f t a ha
    apply Coded.plane (hz.scope t) (t.wide hw)
    intro Z Ξ g p i hi
    let b := t.trans p
    let j := fun z => (⟨(i z).val,(i z).isLt.trans_eq (mul_comm ..)⟩ :
      Fin (k (f (g z))*d (f (g z))))
    have hu := Coded.unpair (i:=j) hi (hd.num.scope b)
    have h := (Coded.scope ha p).letter (hk.scope b) (hm.cards.num.scope b)
      (i:=fun z => (finProdFinEquiv.symm (j z)).1) hu.1
    exact Coded.digit (l:=l)
      (u:=fun z => a (g z) (finProdFinEquiv.symm (j z)).1)
      h (hd.scope b) (i:=fun z => (finProdFinEquiv.symm (j z)).2) hu.2

end BSV2.Appendix.Gen.Emit
