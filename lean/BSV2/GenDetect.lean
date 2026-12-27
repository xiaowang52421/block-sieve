import BSV2.GenVector

/-! Predicates implemented by scalar programs with the same bounds. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Classical
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X} {P Q : X → Prop}
  {a b d : X → ℕ}

def Detect (Γ : Scope X) (P : X → Prop) :=
  Calc Γ (fun x => if P x then 1 else 0)

theorem Calc.test (ha : Calc Γ a) (hb : Calc Γ b) : Detect Γ (fun x => a x=b x) := by
  unfold Detect
  apply (ha.eq hb).congr
  intro x
  split <;> simp_all

theorem Calc.less (ha : Calc Γ a) (hb : Calc Γ b) : Detect Γ (fun x => a x<b x) := by
  unfold Detect
  apply (ha.lt hb).congr
  intro x
  split <;> simp_all

namespace Detect

theorem scope (h : Detect Γ P) (p : Link Γ Δ f) : Detect Δ (fun y => P (f y)) :=
  Calc.scope h p

theorem congr (h : Detect Γ P) (e : ∀ x, P x ↔ Q x) : Detect Γ Q :=
  (show P=Q from funext fun x => propext (e x)) ▸ h

theorem cases (h : Detect Γ P)
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Calc Δ (fun y => a (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Calc Δ (fun y => a (f y))) : Calc Γ a :=
  Calc.cases (P:=P) h yes no

theorem branch [DecidablePred P] (h : Detect Γ P)
    (yes : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, P (f y)) → Calc Δ (fun y => b (f y)))
    (no : ∀ {Y : Type} {Δ : Scope Y} {f : Y → X}, Link Γ Δ f →
      (∀ y, ¬P (f y)) → Calc Δ (fun y => d (f y))) :
    Calc Γ (fun x => if P x then b x else d x) :=
  h.cases (fun t ht => (yes t ht).congr fun y => (ite_eq_left (ht y)).symm)
    (fun t ht => (no t ht).congr fun y => (ite_eq_right (ht y)).symm)

theorem ite [DecidablePred P] (h : Detect Γ P) (hb : Calc Γ b) (hd : Calc Γ d) :
    Calc Γ (fun x => if P x then b x else d x) :=
  h.branch (fun p _ => hb.scope p) (fun p _ => hd.scope p)

theorem neg (h : Detect Γ P) : Detect Γ (fun x => ¬ P x) := by
  unfold Detect at *
  apply (h.test (.const 0)).congr
  intro x
  simp

theorem and (h : Detect Γ P) (q : Detect Γ Q) : Detect Γ (fun x => P x ∧ Q x) := by
  unfold Detect at *
  apply (h.mul q).congr
  intro x
  by_cases hp : P x <;> simp [hp]

end Detect
end BSV2.RAM.Gen
