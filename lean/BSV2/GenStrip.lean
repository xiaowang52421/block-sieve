import BSV2.GenPlan
import BSV2.GenTickRequest

/-! Contiguous, possibly padded output of known length with a
specification relative to an arbitrary base address. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A} {n m : A → ℕ}
  {P Q : A → ℕ → Mem → Prop}

def Strip (Γ : Scope A) (n : A → ℕ) (P : A → ℕ → Mem → Prop) :=
  ∃ F, Column Γ n F ∧ ∀ x a w, ArrayAt w a (n x) (F x) → P x a w

namespace Strip

theorem output (h : Strip Γ n P) : Build Γ (fun x w => P x (Γ.free x) w) := by
  obtain ⟨F,c,h⟩ := h
  exact c.output.implies (fun x w => h x (Γ.free x) w)

theorem implies (h : Strip Γ n P) (v : ∀ x a w, P x a w → Q x a w) : Strip Γ n Q := by
  obtain ⟨F,c,p⟩ := h
  exact ⟨F,c,fun x a w e => v x a w (p x a w e)⟩

theorem cast (h : Strip Γ n P) (e : ∀ x, n x=m x) : Strip Γ m P := (funext e : n=m) ▸ h

theorem append (h : Strip Γ n P) (k : Strip Γ m Q) :
    Strip Γ (fun x => n x+m x) (fun x a w => P x a w ∧ Q x (a+n x) w) := by
  obtain ⟨F,c,p⟩ := h
  obtain ⟨G,d,q⟩ := k
  refine ⟨_,c.append d,fun x a w e => ?_⟩
  obtain ⟨u,v⟩ := joined.mp e
  exact ⟨p _ _ _ u,q _ _ _ v⟩

theorem one {a : A → ℕ} (c : Calc Γ a) :
    Strip Γ (fun _ => 1) (fun x i w => w i=a x) :=
  ⟨_,c.single,fun _ _ _ e => at_one.mp e⟩

theorem pad (c : Calc Γ n) (s : Short Γ.toFrame n) :
    Strip Γ n (fun _ _ _ => True) :=
  ⟨fun _ _ => 0,⟨c,s,fun _ _ _ _ _ _ _ => Calc.const 0⟩,fun _ _ _ _ => trivial⟩

end Strip

end BSV2.RAM.Gen
