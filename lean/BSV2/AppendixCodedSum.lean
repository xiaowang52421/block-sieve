import BSV2.AppendixScalar

/-! Runtime dispatch on tagged sums, with the correct local code on
each side. Constructors are recovered only inside the proof. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X : Type} {Γ : Frame X} {A B : X → Type} {n m v : X → ℕ}
  {c : ∀ x, A x ≃ Fin (n x)} {d : ∀ x, B x ≃ Fin (m x)}
  {p : ∀ x, A x ⊕ B x} {P : X → Prop}

theorem Coded.splitSum (hp : Coded Γ (fun x => sumCode (c x) (d x)) p) (hn : Quick Γ n)
    (left : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {a : ∀ y, A (f y)}, Coded Δ (fun y => c (f y)) a →
        (∀ y, p (f y) = .inl (a y)) → Quick Δ (fun y => v (f y)))
    (right : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {b : ∀ y, B (f y)}, Coded Δ (fun y => d (f y)) b →
        (∀ y, p (f y) = .inr (b y)) → Quick Δ (fun y => v (f y))) :
    Quick Γ v := by
  have hl := hp.num.less hn
  apply hl.casesOn
  · intro Y Δ f q h
    have h1 (y : Y) : ∃ a, p (f y) = .inl a := by
      specialize h y
      cases e : p (f y) with
      | inl a => exact ⟨a,rfl⟩
      | inr b =>
        rw [e] at h
        change n (f y)+(d (f y) b).val < n (f y) at h
        omega
    choose a ha using h1
    refine left q (a:=a) ?_ ha
    exact (hp.num.scope q).congr (fun y => by rw [ha];rfl)
  · intro Y Δ f q h
    have h1 (y : Y) : ∃ b, p (f y) = .inr b := by
      specialize h y
      cases e : p (f y) with
      | inl a =>
        rw [e] at h
        exact (h (c (f y) a).isLt).elim
      | inr b => exact ⟨b,rfl⟩
    choose b hb using h1
    refine right q (b:=b) ?_ hb
    refine ((hp.num.scope q).sub (hn.scope q)).congr (fun y => ?_)
    rw [hb]
    exact Nat.add_sub_cancel_left _ _

theorem Coded.splitSumClip {z : X → ℕ} (hp : Coded Γ (fun x => sumCode (c x) (d x)) p) (hn : Clipped Γ z n)
    (hz : ∀ x, (sumCode (c x) (d x) (p x)).val < z x)
    (left : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {a : ∀ y, A (f y)}, Coded Δ (fun y => c (f y)) a →
        (∀ y, p (f y) = .inl (a y)) → Quick Δ (fun y => v (f y)))
    (right : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {b : ∀ y, B (f y)}, Coded Δ (fun y => d (f y)) b →
        (∀ y, p (f y) = .inr (b y)) → Quick Δ (fun y => v (f y))) :
    Quick Γ v := by
  have hl := hn.less hp.num hz
  apply hl.casesOn
  · intro Y Δ f q h
    have h1 (y : Y) : ∃ a, p (f y) = .inl a := by
      specialize h y
      cases e : p (f y) with
      | inl a => exact ⟨a,rfl⟩
      | inr b =>
        rw [e] at h
        change n (f y)+(d (f y) b).val < n (f y) at h
        omega
    choose a ha using h1
    refine left q (a:=a) ?_ ha
    exact (hp.num.scope q).congr (fun y => by rw [ha];rfl)
  · intro Y Δ f q h
    have h1 (y : Y) : ∃ b, p (f y) = .inr b := by
      specialize h y
      cases e : p (f y) with
      | inl a =>
        rw [e] at h
        exact (h (c (f y) a).isLt).elim
      | inr b => exact ⟨b,rfl⟩
    choose b hb using h1
    refine right q (b:=b) ?_ hb
    refine ((hp.num.scope q).sub (hn.num.scope q)).congr (fun y => ?_)
    have hv := hz (f y)
    rw [hb] at hv ⊢
    change n (f y)+(d (f y) (b y)).val < z (f y) at hv
    rw [min_eq_right (show n (f y) ≤ z (f y) by omega)]
    exact Nat.add_sub_cancel_left _ _

theorem Coded.splitOpt {o : ∀ x, Option (A x)}
    (ho : Coded Γ (fun x => optCode (c x)) o)
    (zero : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      (∀ y, o (f y) = none) → Quick Δ (fun y => v (f y)))
    (succ : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, View Γ Δ f →
      ∀ {a : ∀ y, A (f y)}, Coded Δ (fun y => c (f y)) a →
        (∀ y, o (f y) = some (a y)) → Quick Δ (fun y => v (f y))) :
    Quick Γ v := by
  apply ho.eqNone.casesOn zero
  intro Y Δ f q h
  exact succ q ((ho.scope q).the h) (fun y => (Option.some_get _).symm)

end BSV2.Appendix.Gen.Emit
