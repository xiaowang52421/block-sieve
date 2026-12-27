import BSV2.GenTickDFT

/-! An effective relabelling gives a tape on the new carrier.
Its inverse is recovered by finite search on one short axis. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Sync
variable {A B C : Type} {Γ : Scope A} {Δ : Scope B} {Θ : Scope C}
  {f : B → A} {g : C → B} {I J K : A → Type} {n m : A → ℕ}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
  {D : Book Γ I} {U : Book Γ J} {V : Book Γ K}
  {i j : ∀ x, I x} {P R : ∀ x, Tick (AdjoinRoot (Q x)) (I x)}
  {F G : ∀ x, Endo (AdjoinRoot (Q x)) (I x)}

variable {e : ∀ x, I x ≃ J x} {a : ∀ x, J x}

theorem Entry.relabel (h : Entry D E P (fun x => (e x).symm (a x)))
    (he : D.Sends U (fun x => e x)) :
    Entry U E (fun x => (P x).along (e x)) a := by
  refine ⟨he (.refl Γ) h.source,h.scale,?_⟩
  exact h.link.map (r:=fun x => e x) he

theorem run_along {X Y T : Type} [CommRing T] (e : X ≃ Y)
    (p : ℕ → Tick T X) (d : ℕ) :
    Sync.run (fun r => (p r).along e) d = along e (Sync.run p d) := by
  induction d with
  | zero =>
    funext x y
    simp [Sync.run,along]
  | succ d ih =>
    rw [Sync.run,ih,Sync.run]
    funext x y
    obtain ⟨i,rfl⟩ := e.surjective y
    simp [along,Tick.act_along,Function.comp_def]

theorem Tape.transport (h : Tape D E n F) (he : D.Sends U (fun x => e x)) :
    Tape U E n (fun x => along (e x) (F x)) := by
  obtain ⟨p,hp,ep⟩ := h
  refine ⟨fun x a => (p x a).along (e x),?_,fun x => ?_⟩
  · intro B Δ f t a ca ha i hi
    have hv := hp t ca ha (he.symm (r:=e) t hi)
    exact hv.relabel (e:=fun y => e (f y)) (he.scope t)
  rw [run_along,ep]

end BSV2.RAM.Gen
