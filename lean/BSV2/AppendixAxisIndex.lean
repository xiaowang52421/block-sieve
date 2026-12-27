import BSV2.AppendixLayouts

/-! Axis calls implement both the permutation and its inverse by
reading the certified tables one letter at a time. -/
namespace BSV2.Appendix.Gen.Emit
variable {X K : Type} {Γ : Frame X} {A : X → Type} [∀ x, Fintype (A x)]
  {e : ∀ x, A x ≃ Fin (Fintype.card (A x))} {l q : ℕ} [NeZero l]
  {s : ∀ x, A x ≃ Split (A x) l} {k : X → ℕ} {r : K ≃ Fin q}

theorem Layout.split (hs : Coded Γ (fun x => permCode l (e x))
      (fun x => ((s x).toFun,(s x).invFun)))
    (hm : Brief Γ (fun x => Fintype.card (A x))) :
    Layout Γ e (fun x => splitCode (A x) l) s := by
  let b := fun x => splitCode (A x) l
  let u := fun x => ((s x).toFun,(s x).invFun)
  have hh := hm.splitWidth l
  have hz := hs.num.add (.const 1)
  have hb := (hz.clip hm.num).pow hh hz
  have hf := Coded.fstClip (c:=fun x => funCode (e x) (b x))
    (d:=fun x => funCode (b x) (e x)) (p:=u) hs hb (fun _ => Nat.lt_succ_self _)
  have hi := Coded.sndClip (c:=fun x => funCode (e x) (b x))
    (d:=fun x => funCode (b x) (e x)) (p:=u) hs hb (fun _ => Nat.lt_succ_self _)
  exact ⟨fun _ _ _ p _ a => (hf.scope p).atArg a (p.short hm.short) (hh.num.scope p),
    fun _ _ _ p _ a => (hi.scope p).atArg a (p.short hh.short) (hm.num.scope p)⟩

def axisCode (A : Type) [Fintype A] (l k : ℕ) [NeZero l] :=
  prodCode (wordCode (Equiv.refl (Fin (Fintype.card A/l))) k) (planeOrder l k)

theorem Layout.axis (hs : Layout Γ e (fun x => splitCode (A x) l) s)
    (hm : Brief Γ (fun x => Fintype.card (A x))) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => Fintype.card (A x)^k x))
    (hl : Quick Γ (fun x => l^k x)) :
    Layout Γ (fun x => wordCode (e x) (k x)) (fun x => axisCode (A x) l (k x))
      (fun x => axisOrder (s x) (k x)) := by
  have hu := hm.div (.const l)
  have hv : Wide Γ (fun x => (Fintype.card (A x)/l)^k x) :=
    hw.mono (fun _ => Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
  constructor
  · intro Y Δ f p a ha
    let b := fun y => axisOrder (s (f y)) (k (f y)) (a y)
    have hb : Coded Δ (fun y => wordCode (Equiv.refl (Fin (Fintype.card (A (f y))/l)))
        (k (f y))) (fun y => (b y).1) := by
      apply Coded.word (hk.scope p) (hu.num.scope p) (p.wide hv)
      intro Z Ξ g t i hi
      let j := p.trans t
      have h := hs.fwd j ((Coded.scope ha t).letter (hk.scope j) (hm.num.scope j) (i:=i) hi)
      exact Coded.fst (c:=fun _ => Equiv.refl _) (d:=fun _ => (digitEquiv l).symm)
        (p:=fun z => s (f (g z)) (a (g z) (i z))) h (.const l)
    have hc : Coded Δ (fun y => planeOrder l (k (f y))) (fun y => (b y).2) := by
      apply Coded.plane (hk.scope p) (p.wide hl.wide)
      intro Z Ξ g t i hi
      let j := p.trans t
      have h := hs.fwd j ((Coded.scope ha t).letter (hk.scope j) (hm.num.scope j) (i:=i) hi)
      exact Coded.snd (c:=fun _ => Equiv.refl _) (d:=fun _ => (digitEquiv l).symm)
        (p:=fun z => s (f (g z)) (a (g z) (i z))) h (.const l)
    exact hb.pair hc (hl.scope p)
  · intro Y Δ f p a ha
    apply Coded.word (hk.scope p) (hm.num.scope p) (p.wide hw)
    intro Z Ξ g t i hi
    let j := p.trans t
    have hb := Coded.fst (c:=fun y => wordCode (Equiv.refl _) (k (f y)))
      (d:=fun y => planeOrder l (k (f y))) (p:=a) ha (hl.scope p)
    have hc := Coded.snd (c:=fun y => wordCode (Equiv.refl _) (k (f y)))
      (d:=fun y => planeOrder l (k (f y))) (p:=a) ha (hl.scope p)
    have hu' := (hb.scope t).letter (hk.scope j) (hu.num.scope j) (i:=i) hi
    have hv' := (hc.scope t).digit (hk.scope j) (i:=i) hi
    exact hs.inv j (hu'.pair hv'.asCoded (.const l))

theorem Indexed.axis {P : ∀ x, DAG K (Plane l (k x)) (Plane l (k x))}
    (hs : Coded Γ (fun x => permCode l (e x))
      (fun x => ((s x).toFun,(s x).invFun)))
    (hm : Brief Γ (fun x => Fintype.card (A x))) (hk : Brief Γ k)
    (hw : Wide Γ (fun x => Fintype.card (A x)^k x))
    (h : Indexed Γ r (fun x => planeOrder l (k x)) (fun x => planeOrder l (k x)) P) :
    Indexed Γ r (fun x => wordCode (e x) (k x)) (fun x => wordCode (e x) (k x))
      (fun x => axisDAG (s x) (P x)) := by
  have he := (Layout.split hs hm).axis hm hk hw h.inputs
  have hv : Wide Γ (fun x => (Fintype.card (A x)/l)^k x) :=
    hw.mono (fun _ => Nat.pow_le_pow_left (Nat.div_le_self _ _) _)
  have hn := hm.num.power hk hw
  have ht := h.tile (fun x => wordCode (Equiv.refl (Fin (Fintype.card (A x)/l))) (k x))
    ((hm.div (.const l)).num.power hk hv)
  exact (ht.input hn he.inv).post hn he.fwd

end BSV2.Appendix.Gen.Emit
