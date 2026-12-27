import BSV2.AppendixIndexedDirect

/-! Joining two digit planes, with an explicit short fringe pass. -/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} {Γ : Frame X} {l q : ℕ} [NeZero l] {r : K ≃ Fin q}
  {d k : X → ℕ}

theorem sum_refl {u v : ℕ} (i : Fin (u+v)) :
    (sumCode (Equiv.refl (Fin u)) (Equiv.refl (Fin v))) (finSumFinEquiv.symm i) = i := by
  obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  cases a <;> rfl

theorem Layout.separate (hd : Brief Γ d) (hk : Brief Γ k)
    (hu : Quick Γ (fun x => l^d x)) (hv : Quick Γ (fun x => l^k x)) :
    Layout Γ (fun x => planeOrder l (d x+k x))
      (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => Gen.separate l (d x) (k x)) := by
  have hm := hd.add hk
  constructor
  · intro Y Δ f t a ha
    let b := fun y => Gen.separate l (d (f y)) (k (f y)) (a y)
    have hl : Coded Δ (fun y => planeOrder l (d (f y))) (fun y => (b y).1) := by
      apply Coded.plane (hd.scope t) (t.wide hu.wide)
      intro Z Ξ g p i hi
      exact (Coded.scope ha p).digit (hm.scope (t.trans p))
        (i:=fun z => finSumFinEquiv (.inl (i z))) hi
    have hr : Coded Δ (fun y => planeOrder l (k (f y))) (fun y => (b y).2) := by
      apply Coded.plane (hk.scope t) (t.wide hv.wide)
      intro Z Ξ g p i hi
      exact (Coded.scope ha p).digit (hm.scope (t.trans p))
        (i:=fun z => finSumFinEquiv (.inr (i z))) ((hd.num.scope (t.trans p)).add hi)
    exact hl.pair hr (hv.scope t)
  · intro Y Δ f t a ha
    have hw : Wide Γ (fun x => l^(d x+k x)) :=
      (hu.wide.mul hv.wide).congr (fun _ => (pow_add ..).symm)
    have hl := Coded.fst ha (hv.scope t)
    have hr := Coded.snd ha (hv.scope t)
    apply Coded.plane (hm.scope t) (t.wide hw)
    intro Z Ξ g p i hi
    let b := t.trans p
    have hh : Coded Ξ (fun z => sumCode (Equiv.refl (Fin (d (f (g z)))))
        (Equiv.refl (Fin (k (f (g z)))))) (fun z => finSumFinEquiv.symm (i z)) :=
      hi.congr (fun z => congrArg Fin.val (sum_refl (i z)).symm)
    change Quick Ξ (fun z => ((digitEquiv l).symm
      (Sum.elim (a (g z)).1 (a (g z)).2 (finSumFinEquiv.symm (i z)))).val)
    apply hh.splitSum (hd.num.scope b)
    · intro U Θ j u s hs he
      exact (((hl.scope p).scope u).digit (hd.scope (b.trans u)) (i:=s) hs).num.congr
        (fun y => by rw [he];rfl)
    · intro U Θ j u s hs he
      exact (((hr.scope p).scope u).digit (hk.scope (b.trans u)) (i:=s) hs).num.congr
        (fun y => by rw [he];rfl)

variable [CommRing K]

theorem Indexed.backPass (F : Phase K l) (hd : Brief Γ d)
    (hu : Brief Γ (fun x => l^d x)) (hv : Quick Γ (fun x => l^k x)) :
    Indexed Γ r (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => Gen.backPass F (d x) (k x)) := by
  have h := (Indexed.direct (r:=r) F hd hu).tile (fun x => planeOrder l (k x)) hv
  have hs := Layout.swap (a:=fun x => planeOrder l (d x)) (b:=fun x => planeOrder l (k x))
    hu.num hv
  have hn := hu.num.mul hv
  exact (h.input hn hs.inv).post hn hs.fwd

theorem Indexed.joinPass (F : Phase K l) (hd : Brief Γ d) (hk : Brief Γ k)
    (hu : Brief Γ (fun x => l^d x)) (hv : Quick Γ (fun x => l^k x))
    {Q : ∀ x, DAG K (Plane l (d x) × Plane l (k x)) (Plane l (d x) × Plane l (k x))}
    (h : Indexed Γ r (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x)))
      (fun x => prodCode (planeOrder l (d x)) (planeOrder l (k x))) Q) :
    Indexed Γ r (fun x => planeOrder l (d x+k x)) (fun x => planeOrder l (d x+k x))
      (fun x => Gen.joinPass F (Q x)) := by
  have hs := Layout.separate hd hk hu.num hv
  have hn := (hu.num.mul hv).congr (b:=fun x => l^(d x+k x)) (fun _ => (pow_add ..).symm)
  exact ((h.seq (Indexed.backPass F hd hu hv)).input hn hs.inv).post hn hs.fwd

end BSV2.Appendix.Gen.Emit
