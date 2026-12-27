import BSV2.GenFlatQuery

/-! A local command with polynomial word and time bounds gives a uniformly computable output interval. The command can be replayed for each requested word. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {n u d i a B T L j : X → ℕ} {P : X → Mem → Prop} {q : Cmd}

variable {Q : X → Mem → Prop} {F : X → ℕ → ℕ} {W : X → ℕ}

theorem SourceRuns.strip (h : SourceRuns P u d B T q Q) (p : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (hs : Short Γ.toFrame B) (ht : Short Γ.toFrame T)
    (cj : Calc Γ j) (cl : Calc Γ L) (sl : Short Γ.toFrame L)
    (hw : Wide Γ.toFrame W) (hf : ∀ x i, i < L x → F x i ≤ W x)
    (read : ∀ x v, Q x v → ArrayAt v (j x) (L x) (F x)) :
    Strip Γ L (fun x a w => ArrayAt w a (L x) (F x)) := by
  refine ⟨F,⟨cl,sl,?_⟩,fun _ _ _ e => e⟩
  intro Y Δ f t i ci hi
  exact (h.scope f).get (p.scope t) (cu.scope t) (cd.scope t) ((cj.scope t).add ci)
    (t.short hs) (t.short ht) ((t.wide hw).mono (fun y => hf (f y) (i y) (hi y)))
    (fun y v hv => read (f y) v hv (i y) (hi y))

end BSV2.RAM.Gen
