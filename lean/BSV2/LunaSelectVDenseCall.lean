import BSV2.AppendixTask
import BSV2.RAMArgs

/-! Evaluate a finite list of quick arguments and call a fixed command. -/
namespace BSV2.Appendix.Gen.Emit

open RAM
variable {X : Type} {Γ : Frame X}

inductive QuickArgs (Γ : Frame X) : (X → List ℕ) → Prop
  | nil : QuickArgs Γ (fun _ => [])
  | cons {v : X → ℕ} {vs : X → List ℕ} :
      Quick Γ v → QuickArgs Γ vs → QuickArgs Γ (fun x => v x :: vs x)

private theorem args_peak {m s : Mem} {b c t : ℕ} {vs : List ℕ} {es : List Expr}
    (h : Args m s b t vs es) (hb : b ≤ c) : Args m s c t vs es := by
  induction h with
  | nil => exact .nil
  | cons hv hs ih => exact .cons (raisePeak hv hb) ih

namespace QuickArgs

theorem realize {vs : X → List ℕ} (h : QuickArgs Γ vs) :
    ∃ (es : List Expr) (B T : X → ℕ), Wide Γ B ∧ Short Γ T ∧
      ∀ x, Args (Γ.mem x) (Γ.regs x) (B x) (T x) (vs x) es := by
  induction h with
  | nil =>
    exact ⟨[],fun _ => 0,fun _ => 0,.const 0,.const 0,fun _ => .nil⟩
  | @cons v vs hv hs ih =>
    obtain ⟨e,B,T,hB,hT,he⟩ := hv.realize
    obtain ⟨es,C,S,hC,hS,he'⟩ := ih
    exact ⟨e::es,fun x => max (B x) (C x),fun x => T x+1+S x,
      hB.max hC,(hT.add (.const 1)).add hS,fun x =>
        .cons (raisePeak (he x) (le_max_left _ _))
          (args_peak (he' x) (le_max_right _ _))⟩

end QuickArgs

theorem Task.invoke {vs : X → List ℕ} {R B T : X → ℕ} {P : X → Mem → Prop}
    (q : Cmd) (ha : QuickArgs Γ vs) (hr : ∀ x, 1 ≤ R x)
    (hb : Wide Γ B) (ht : Budget Γ R T)
    (run : ∀ x, ∃ w, Cmd.Runs (Γ.mem x) (frame (Γ.regs x) (vs x))
      (B x) (T x) w q ∧ P x w) : Task Γ R P := by
  obtain ⟨es,C,S,hC,hS,he⟩ := ha.realize
  refine ⟨.call es q,fun x => max (B x) (C x),fun x => S x+T x,
    hb.max hC,(Budget.short hS hr).add ht,fun x => ?_⟩
  obtain ⟨w,hw,hp⟩ := run x
  exact ⟨w,Cmd.call_ok (args_peak (he x) (le_max_right _ _))
    (raisePeak hw (le_max_left _ _)),hp⟩

end BSV2.Appendix.Gen.Emit
