import BSV2.GenSeriesCoeffs

/-! An actual bounded loop generates a column for any indexed family of points. Repeated points require no division in the execution semantics. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

open Coding.Lagrange
variable {z : ∀ x, Fin (n x) → AdjoinRoot (Q x)} {j k : ∀ x, Fin (n x)}

def Nodes (E : Ext Γ Q) (n : A → ℕ) (z : ∀ x, Fin (n x) → AdjoinRoot (Q x)) :=
  ∀ ⦃B : Type⦄ ⦃Δ : Scope B⦄ ⦃f : B → A⦄, ∀ t : Link Γ Δ f,
    ∀ ⦃i : ∀ y, Fin (n (f y))⦄, Calc Δ (fun y => (i y).val) →
      Elt (E.scope t) (fun y => z (f y) (i y))

theorem Nodes.get (h : Nodes E n z) (cj : Calc Γ (fun x => (j x).val)) :
    Elt E (fun x => z x (j x)) := h (.refl _) cj

variable [Fact (1<b)]

theorem Nodes.column (h : Nodes E n z) (ops : UnitOps E) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (cj : Calc Γ (fun x => (j x).val)) :
    Coeffs E n (fun x => col (z x) (j x) (n x)) := by
  apply Values.loop (F:=fun x i => (col (z x) (j x) i).coeff) E cn hn cn hn (Coeffs.initial E n)
  intro B Δ f t i ci hi prev
  have v : Coeffs (E.scope t) (fun y => n (f y)) (fun y => col (z (f y)) (j (f y)) (i y)) :=
    prev
  have u := v.grow (ops.scope t) ((h.get cj).scope t) (h t (i:=fun y => ⟨i y,hi y⟩) ci)
  apply Values.make
  intro C Θ g w r cr hr
  have hl := Values.get (v.scope w) cr hr
  have hm := Values.get (u.scope w) cr hr
  apply (Elt.ite (((cj.scope t).test ci).scope w) hl hm).congr
  intro a
  simp only [step (hi (g a))]
  split <;> rfl

end BSV2.RAM.Gen
