import BSV2.GenSeriesColumn
import BSV2.Recover

/-! Build inverse entries and apply the power-basis representation used by the decoder. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {b : ℕ} {Q : A → (ZMod b)[X]} {E : Ext Γ Q} {m n i : A → ℕ}
  {V W : ∀ x, ℕ → AdjoinRoot (Q x)}

open Coding.Lagrange
variable {z : ∀ x, Fin (n x) → AdjoinRoot (Q x)} {j k : ∀ x, Fin (n x)}
variable [Fact (1<b)]

theorem Nodes.inverse (h : Nodes E n z) (ops : UnitOps E) (cn : Calc Γ n) (hn : Short Γ.toFrame n)
    (hz : ∀ x, Coding.Separated (z x))
    (ck : Calc Γ (fun x => (k x).val)) (cj : Calc Γ (fun x => (j x).val)) :
    Elt E (fun x => (Matrix.vandermonde (z x))⁻¹ (k x) (j x)) := by
  have q := h.column ops cn hn cj
  exact (Values.get q ck (fun x => (k x).isLt)).congr fun x => (Coding.Lagrange.entry (hz x) _ _).symm

theorem Elt.rho {v : ∀ x, AdjoinRoot (Q x)} (hv : Elt E v)
    {a r : ∀ x, Fin (Q x).natDegree} (ca : Calc Γ (fun x => (a x).val))
    (cr : Calc Γ (fun x => (r x).val)) :
    Residue Γ (fun x => (PowerVec.ofBasis (powerBasis' (E.monic x))).rho (v x) (a x) (r x)) :=
  (hv.mulRootPow cr (E.small.mono fun x => (r x).isLt.le)).get ca (fun x => (a x).isLt)

end BSV2.RAM.Gen
