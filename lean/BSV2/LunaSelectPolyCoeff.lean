import BSV2.PolyTapeBase
import BSV2.AppendixParameters
import BSV2.AppendixClipped

/-! Uniform coefficient queries in the residue ring. -/
namespace BSV2.Appendix.Product.Tape

open BSV2.Appendix.Gen.Emit

variable {X Y : Type} {Γ : BSV2.Appendix.Gen.Emit.Frame X} {Δ : BSV2.Appendix.Gen.Emit.Frame Y} {f : Y → X} {b : ℕ}

def Coeff (Γ : BSV2.Appendix.Gen.Emit.Frame X) (a : X → ZMod b) :=
  Brief Γ (fun x => (a x).val)

namespace Coeff

variable {a c : X → ZMod b}

theorem const (z : ZMod b) : Coeff Γ (fun _ => z) := Brief.const _

theorem scope (h : Coeff Γ a) (p : View Γ Δ f) :
    Coeff Δ (fun y => a (f y)) := (show Brief Γ _ from h).scope p

theorem add [NeZero b] (h : Coeff Γ a) (g : Coeff Γ c) :
    Coeff Γ (fun x => a x + c x) := by
  have ha : Brief Γ (fun x => (a x).val) := h
  have hc : Brief Γ (fun x => (c x).val) := g
  exact ((ha.add hc).mod (Brief.const b).num).congr
    (fun x => (ZMod.val_add (a x) (c x)).symm)

theorem mul (h : Coeff Γ a) (g : Coeff Γ c) :
    Coeff Γ (fun x => a x * c x) := by
  have ha : Brief Γ (fun x => (a x).val) := h
  have hc : Brief Γ (fun x => (c x).val) := g
  exact ((ha.mul hc).mod (Brief.const b).num).congr
    (fun x => (ZMod.val_mul (a x) (c x)).symm)

theorem neg [NeZero b] (h : Coeff Γ a) : Coeff Γ (fun x => -a x) := by
  have ha : Brief Γ (fun x => (a x).val) := h
  exact (((Brief.const b).sub ha.num).mod (Brief.const b).num).congr
    (fun x => (ZMod.neg_val' (a x)).symm)

theorem pow [NeZero b] {k : X → ℕ} (h : Coeff Γ a) (hk : Brief Γ k) :
    Coeff Γ (fun x => (a x) ^ (k x)) := by
  have ha : Brief Γ (fun x => (a x).val) := h
  refine ⟨?_, (Brief.const b).short.mono (fun x => (ZMod.val_lt _).le)⟩
  refine hk.num.fold hk.short (fun x i => ((a x)^i).val)
    ⟨_,Bound.const b,fun x i _ => (ZMod.val_lt _).le⟩
    ((Quick.const ((1 : ZMod b).val)).congr (fun _ => by simp)) ?_
  intro Y Δ f p i hi _ hv
  exact ((hv.mul (ha.scope p).num).rem (Quick.const b)
    (fun _ => NeZero.pos b)).congr
      (fun y => by rw [pow_succ, ZMod.val_mul])

end Coeff
end BSV2.Appendix.Product.Tape


