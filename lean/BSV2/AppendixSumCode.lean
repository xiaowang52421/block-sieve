import BSV2.AppendixRingCode

/-! Runtime dispatch on tagged sums, with the correct local code on
each side. Constructors are recovered only inside the proof. -/
namespace BSV2.Appendix.Gen
open RAM
variable {X : Type} {s : X → Mem} {A B : X → Type} {n m v : X → ℕ}
  {c : ∀ x, A x ≃ Fin (n x)} {d : ∀ x, B x ≃ Fin (m x)}
  {p : ∀ x, A x ⊕ B x} {P : X → Prop}

theorem Given.splitSum (hp : Given s (fun x => sumCode (c x) (d x)) p) (hn : Can s n)
    (left : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {a : ∀ y, A (f y)}, Given r (fun y => c (f y)) a →
        (∀ y, p (f y) = .inl (a y)) → Can r (fun y => v (f y)))
    (right : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {b : ∀ y, B (f y)}, Given r (fun y => d (f y)) b →
        (∀ y, p (f y) = .inr (b y)) → Can r (fun y => v (f y))) :
    Can s v := by
  have hl := hp.num.less hn
  apply hl.casesOn
  · intro Y r f q h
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
  · intro Y r f q h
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

theorem Given.testSum (hp : Given s (fun x => sumCode (c x) (d x)) p) (hn : Can s n)
    (left : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {a : ∀ y, A (f y)}, Given r (fun y => c (f y)) a →
        (∀ y, p (f y) = .inl (a y)) → Check r (fun y => P (f y)))
    (right : ∀ {Y : Type} {r : Y → Mem} {f : Y → X}, Access s r f →
      ∀ {b : ∀ y, B (f y)}, Given r (fun y => d (f y)) b →
        (∀ y, p (f y) = .inr (b y)) → Check r (fun y => P (f y))) :
    Check s P :=
  hp.splitSum (v:=fun x => bit (P x)) hn
    (fun {_ _ _} q {_} a e => left q a e)
    (fun {_ _ _} q {_} b e => right q b e)

end BSV2.Appendix.Gen
