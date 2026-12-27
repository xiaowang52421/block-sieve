import BSV2.LunaMovesFlatWideGet

/-! A bounded local generator supplies an indexed table by replaying it.
The saved prefix must remain available for subsequent requests. -/
namespace BSV2.RAM.Gen

open Appendix.Gen.Emit

variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {nIn n u d Bnd T L W : A → ℕ} {P Q : A → Mem → Prop}
  {cmd : Cmd} {F : A → ℕ → ℕ}

theorem SourceRuns.table (h : SourceRuns P u d Bnd T cmd Q) (p : InputBlock Γ nIn P)
    (cu : Calc Γ u) (cd : Calc Γ d) (hb : Wide Γ.toFrame Bnd)
    (ht : Short Γ.toFrame T) (hl : Short Γ.toFrame L)
    (hw : Wide Γ.toFrame W) (hf : ∀ x i, i<n x → F x i ≤ W x)
    (read : ∀ x v, Q x v → ∀ i, i<n x → v i=F x i)
    (keep : ∀ x m v, P x m → Cmd.Runs m (frame 0 [u x,d x]) (Bnd x) (T x) v cmd →
      Q x v → Keeps 0 (L x) m v) : Table Γ n F := by
  intro Y Δ f t i ci hi
  exact (h.scope f).get_wide (p.scope t) (cu.scope t) (cd.scope t) ci
    (t.wide hb) (t.short ht) (t.short hl)
    ((t.wide hw).mono (fun y => hf (f y) (i y) (hi y)))
    (fun y v hv => read (f y) v hv (i y) (hi y))
    (fun y m v hm hr hv => keep (f y) m v hm hr hv)

end BSV2.RAM.Gen
