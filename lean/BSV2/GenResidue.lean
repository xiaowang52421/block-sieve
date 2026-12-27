import BSV2.GenSearch

/-! Scalar operations in the fixed base ring use least nonnegative
representatives. The natural-number subtraction must not underflow. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
  {b : ℕ} {a c : X → ZMod b} {n : X → ℕ}

def Residue (Γ : Scope X) (a : X → ZMod b) :=
  Calc Γ (fun x => (a x).val)

namespace Residue

theorem val (h : Residue Γ a) : Calc Γ (fun x => (a x).val) := h

theorem scope (h : Residue Γ a) (p : Link Γ Δ f) : Residue Δ (fun y => a (f y)) :=
  h.val.scope p

theorem congr (h : Residue Γ a) (he : ∀ x, a x=c x) : Residue Γ c :=
  h.val.congr fun x => congrArg ZMod.val (he x)

theorem const (z : ZMod b) : Residue Γ (fun _ => z) := Calc.const _

section
variable [NeZero b]

theorem test (ha : Residue Γ a) (hc : Residue Γ c) : Detect Γ (fun x => a x=c x) :=
  (ha.val.test hc.val).congr fun _ => (ZMod.val_injective _).eq_iff

theorem ofNat (cn : Calc Γ n) : Residue Γ (fun x => (n x : ZMod b)) :=
  (cn.rem (.const b) (fun _ => NeZero.pos _)).congr fun _ => (ZMod.val_natCast ..).symm

theorem add (ha : Residue Γ a) (hc : Residue Γ c) : Residue Γ (fun x => a x+c x) :=
  ((ha.val.add hc.val).rem (.const b) (fun _ => NeZero.pos _)).congr
    fun _ => (ZMod.val_add ..).symm

theorem mul (ha : Residue Γ a) (hc : Residue Γ c) : Residue Γ (fun x => a x*c x) :=
  ((ha.val.mul hc.val).rem (.const b) (fun _ => NeZero.pos _)).congr
    fun _ => (ZMod.val_mul ..).symm

theorem neg (ha : Residue Γ a) : Residue Γ (fun x => -a x) := by
  apply (ofNat (b:=b) ((Calc.const b).sub ha.val)).congr
  intro x
  rw [Nat.cast_sub (ZMod.val_lt _).le,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_sub]

theorem sub (ha : Residue Γ a) (hc : Residue Γ c) : Residue Γ (fun x => a x-c x) :=
  (ha.add hc.neg).congr fun _ => (sub_eq_add_neg ..).symm

end

theorem branch {P : X → Prop} [DecidablePred P] (h : Detect Γ P)
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Residue Δ (fun y => a (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Residue Δ (fun y => c (f y))) :
    Residue Γ (fun x => if P x then a x else c x) := by
  apply h.cases
  · intro Y Δ f p h
    exact (yes p h).val.congr fun y => by simp only [h y,↓reduceIte]
  intro Y Δ f p h
  exact (no p h).val.congr fun y => by simp only [h y,↓reduceIte]

theorem ite {P : X → Prop} [DecidablePred P] (h : Detect Γ P) (ha : Residue Γ a)
    (hc : Residue Γ c) : Residue Γ (fun x => if P x then a x else c x) :=
  branch h (fun p _ => ha.scope p) (fun p _ => hc.scope p)

end Residue
end BSV2.RAM.Gen
