import BSV2.AppendixIndexedSparse

/-! A layout is a change of address whose two directions are uniformly
implementable in the RAM language. -/
namespace BSV2.Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X} {A B C D : X → Type}
  {n m p q : X → ℕ} {a : ∀ x, A x ≃ Fin (n x)} {b : ∀ x, B x ≃ Fin (m x)}
  {c : ∀ x, C x ≃ Fin (p x)} {d : ∀ x, D x ≃ Fin (q x)}

structure Layout (Γ : Frame X) (a : ∀ x, A x ≃ Fin (n x)) (b : ∀ x, B x ≃ Fin (m x))
    (s : ∀ x, A x ≃ B x) : Prop where
  fwd : Wire Γ a b (fun x => s x)
  inv : Wire Γ b a (fun x => (s x).symm)

namespace Layout
variable {s : ∀ x, A x ≃ B x}

theorem scope (h : Layout Γ a b s) (t : View Γ Δ f) :
    Layout Δ (fun y => a (f y)) (fun y => b (f y)) (fun y => s (f y)) :=
  ⟨h.fwd.scope t,h.inv.scope t⟩

theorem identity (a : ∀ x, A x ≃ Fin (n x)) :
    Layout Γ a a (fun _ => Equiv.refl _) := ⟨Wire.identity _,Wire.identity _⟩

theorem numeric (h : ∀ x i, (a x i).val = (b x (s x i)).val) :
    Layout Γ a b s := by
  constructor
  · exact fun _ _ _ _ _ hi => hi.num.congr (fun _ => h ..)
  · intro Y Δ f t i hi
    exact hi.num.congr (fun y => by rw [h,Equiv.apply_symm_apply])

theorem symm (h : Layout Γ a b s) : Layout Γ b a (fun x => (s x).symm) := ⟨h.inv,h.fwd⟩

theorem trans {u : ∀ x, B x ≃ C x} (h : Layout Γ a b s) (k : Layout Γ b c u) :
    Layout Γ a c (fun x => (s x).trans (u x)) := ⟨k.fwd.comp h.fwd,h.inv.comp k.inv⟩

theorem swap (hn : Quick Γ n) (hm : Quick Γ m) :
    Layout Γ (fun x => prodCode (a x) (b x)) (fun x => prodCode (b x) (a x))
      (fun _ => Equiv.prodComm ..) := by
  constructor
  · intro Y Δ f t i hi
    exact (Coded.snd hi (hm.scope t)).pair (Coded.fst hi (hm.scope t)) (hn.scope t)
  · intro Y Δ f t i hi
    exact (Coded.snd hi (hn.scope t)).pair (Coded.fst hi (hn.scope t)) (hm.scope t)

theorem prod {u : ∀ x, C x ≃ D x} (h : Layout Γ a b s) (k : Layout Γ c d u)
    (hp : Quick Γ p) (hq : Quick Γ q) :
    Layout Γ (fun x => prodCode (a x) (c x)) (fun x => prodCode (b x) (d x))
      (fun x => (s x).prodCongr (u x)) := by
  constructor
  · intro Y Δ f t i hi
    exact (h.fwd t (Coded.fst hi (hp.scope t))).pair
      (k.fwd t (Coded.snd hi (hp.scope t))) (hq.scope t)
  · intro Y Δ f t i hi
    exact (h.inv t (Coded.fst hi (hq.scope t))).pair
      (k.inv t (Coded.snd hi (hq.scope t))) (hp.scope t)

end Layout

variable {l : ℕ} [NeZero l] {k : X → ℕ}
  {u : ∀ x, Plane l (k x)}

theorem Coded.plane (hk : Brief Γ k) (hw : Wide Γ (fun x => l^k x))
    (u : ∀ x, Plane l (k x))
    (step : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {i : ∀ y, Fin (k (f y))}, Quick Δ (fun y => (i y).val) →
        Scalar Δ (digitEquiv l).symm (fun y => u (f y) (i y))) :
    Coded Γ (fun x => planeOrder l (k x)) u :=
  Coded.build (c:=fun _ => Equiv.refl _) (d:=fun _ => (digitEquiv l).symm) hk
    (.const l) hw u (fun {_ _ _} p {i} hi => step p (i:=i) hi)

theorem Coded.digit (hu : Coded Γ (fun x => planeOrder l (k x)) u)
    (hk : Brief Γ k) {i : ∀ x, Fin (k x)} (hi : Quick Γ (fun x => (i x).val)) :
    Scalar Γ (digitEquiv l).symm (fun x => u x (i x)) :=
  Coded.atArg (c:=fun _ => Equiv.refl _) (d:=fun _ => (digitEquiv l).symm)
    (g:=u) (a:=i) hu hi hk.short (.const l)

end BSV2.Appendix.Gen.Emit
