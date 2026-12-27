import BSV2.RAMWorkSeq
import BSV2.RAMArgs

/-! Operand lists for black-box calls to already verified RAM programs.
Argument evaluation and all saves are charged in the caller. -/
namespace BSV2.RAM
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : Y → X}
  {R S a b : X → ℕ} {P Q : X → Mem → Prop}

theorem Args.expand {m s : Mem} {B C t : ℕ} {xs : List ℕ} {es : List Expr}
    (h : Args m s B t xs es) (hc : B ≤ C) : Args m s C t xs es := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.expand hc) ih

def Ports (Γ : Frame X) (V : X → List ℕ) :=
  ∃ (es : List Expr) (B T : X → ℕ), Wide Γ B ∧ Short Γ T ∧
    ∀ x, Args (Γ.mem x) (Γ.regs x) (B x) (T x) (V x) es

variable {V : X → List ℕ}

theorem Ports.nil : Ports Γ (fun _ => []) :=
  ⟨[],fun _ => 0,fun _ => 0,.const 0,.const 0,fun _ => .nil⟩

theorem Ports.cons (ha : Quick Γ a) (h : Ports Γ V) :
    Ports Γ (fun x => a x :: V x) := by
  obtain ⟨e,B,T,hB,hT,H⟩ := ha.realize
  obtain ⟨es,C,U,hC,hU,G⟩ := h
  exact ⟨e::es,_,_,hB.max hC,(hT.add (.const 1)).add hU,
    fun x => .cons ((H x).expand (le_max_left _ _)) ((G x).expand (le_max_right _ _))⟩

theorem Work.call (c : Cmd) {B : X → ℕ} (args : Ports Γ V) (hB : Wide Γ B)
    (h : ∀ x, ∃ w, Cmd.Runs (Γ.mem x) (frame (Γ.regs x) (V x)) (B x) (R x) w c ∧ P x w) :
    Work Γ R P := by
  obtain ⟨es,C,T,hC,hT,G⟩ := args
  refine ⟨.call es c,_,_,hC.max hB,hT.add (.const 1),fun x => ?_⟩
  obtain ⟨w,W,hw⟩ := h x
  exact ⟨w,(Cmd.call_ok ((G x).expand (le_max_left _ _))
    (W.expand (le_max_right _ _))).mono (by nlinarith),hw⟩

end BSV2.RAM
