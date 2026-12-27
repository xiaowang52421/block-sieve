import BSV2.AppendixPageQueries

/-! Convert a query algorithm into an actual writer. A previously
initialized region may be used only through a proof that it survives
all writes to the current page. -/
namespace BSV2.Appendix.Gen.Emit
open RAM
variable {X K : Type} {Γ : Frame X} {A B : X → Type} {p u t span R : X → ℕ}
  {c : ∀ x, A x ≃ Fin (p x)} {e : ∀ x, B x ≃ Fin (u x)}
  {q : ℕ} {r : K ≃ Fin q} {P : ∀ x, DAG K (A x) (B x)}

theorem Task.emit (ht : Frozen Γ t) (hs : Frozen Γ span)
    (hr : ∀ x, 1 ≤ R x) (hb : Budget Γ R (fun x => span x+1))
    (hfit : ∀ x, 4*(P x).count+u x ≤ span x)
    (derive : ∀ {Y : Type} {Δ : Frame Y} {f : Y → X}, Live Γ Δ f →
      (∀ y, Keeps (t (f y)) (span (f y)+1) (Γ.mem (f y)) (Δ.mem y)) →
      Indexed Δ r (fun y => c (f y)) (fun y => e (f y)) (fun y => P (f y))) :
    Task Γ R (fun x w => Keeps (t x) (span x+1) (Γ.mem x) w ∧
      Stored r (c x) (e x) (P x) w (t x) (span x)) := by
  refine (Task.fill ht (hs.num.add (.const 1)) hr hb
    (fun x => datum r (c x) (e x) (P x) (span x)) ?_).weaken
      (fun x _ h => ⟨h.1,hfit x,h.2⟩)
  exact fun p _ hi _ hk => (derive p hk).datum (hs p) hi

end BSV2.Appendix.Gen.Emit
