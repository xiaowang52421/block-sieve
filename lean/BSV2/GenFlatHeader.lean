import BSV2.FlatBasic
import BSV2.LunaSectionVDenseStrip

/-! Place the source arguments and the requested offset before the data. The result can be moved to any unused area of a larger generating program. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {n u d i a B T L j : X → ℕ} {P : X → Mem → Prop} {q : Cmd}

def InputBlock (Γ : Scope X) (n : X → ℕ) (P : X → Mem → Prop) :=
  Strip Γ n (fun x t m => P x (Flat.atBase t m))

theorem InputBlock.scope (h : InputBlock Γ n P) (p : Link Γ Δ f) :
    InputBlock Δ (fun y => n (f y)) (fun y => P (f y)) := Strip.scope h p

theorem InputBlock.header (h : InputBlock Γ n P)
    (cu : Calc Γ u) (cd : Calc Γ d) (ci : Calc Γ i) :
    Build Γ (fun x m => m (Γ.free x)=u x ∧ m (Γ.free x+1)=d x ∧
      m (Γ.free x+2)=i x ∧ P x (Flat.atBase (Γ.free x+3) m)) := by
  have hh := (Strip.one cu).append ((Strip.one cd).append ((Strip.one ci).append h))
  exact hh.output

def SourceRuns (P : X → Mem → Prop) (u d B T : X → ℕ) (q : Cmd)
    (Q : X → Mem → Prop) :=
  ∀ x m, P x m → ∃ v, Cmd.Runs m (frame 0 [u x,d x]) (B x) (T x) v q ∧ Q x v

theorem SourceRuns.scope {Q : X → Mem → Prop} (h : SourceRuns P u d B T q Q)
    (f : Y → X) : SourceRuns (fun y => P (f y)) (u ∘ f) (d ∘ f) (B ∘ f) (T ∘ f) q
      (fun y => Q (f y)) := fun y => h (f y)

end BSV2.RAM.Gen
