import BSV2.GenAxisPower

/-! A short-axis root is computed from the actual global root,
the short CRT marker and H binary steps. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

theorem rotor_crt {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
    {N k : A → ℕ} {J : A → Type} [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)]
    (M : ∀ x, Moduli (J x) (N x)) (Z : ∀ x, Phase (AdjoinRoot (Q x)) (N x))
    (i : ∀ x, J x) (cn : Calc Γ N) (ch : Calc Γ k) (sh : Short Γ.toFrame k)
    (he : ∀ x, N x<2^k x) (hz : Elt E (fun x => (Z x).root))
    (cq : Calc Γ (fun x => (M x).q (i x))) (sq : Short Γ.toFrame (fun x => (M x).q (i x))) :
    Rotor E (fun x => (M x).axisPhase (Z x) (i x)) := by
  have cm : Calc Γ (fun x => ((M x).idempotent (i x)).val) :=
    (Mark.generate cn cq sq (fun x => ((M x).prime (i x)).pos)).congr fun x =>
      Mark.idempotent (M x) (i x)
  refine ⟨cq,sq,((hz.geo ch sh cm).1.congr ?_)⟩
  intro x
  exact congrArg Prod.fst (geo_exact (Z x).root
    (((M x).idempotent (i x)).isLt.trans (he x)))

namespace Setup

noncomputable def design (h : Setup Γ p n L S) (d : ℕ) (x : A) := (h.ready x).design d

abbrev AxisNo (h : Setup Γ p n L S) (x : A) := Fin ((h.design 0 x).moduliList.length)

theorem modulus (h : Setup Γ p n L S) (d : ℕ)
    {i : ∀ x, h.AxisNo x} (ci : Calc Γ (fun x => (i x).val)) :
    Calc Γ (fun x => (h.design d x).moduli.q (i x)) ∧
    Short Γ.toFrame (fun x => (h.design d x).moduli.q (i x)) := by
  have a := h.list.get ci (fun x => (i x).isLt)
  exact ⟨a.congr (fun x => item_at (i x).isLt),
    (h.small.add (.const 1)).mono fun x => (h.design d x).axis_le (i x)⟩

theorem axisPhase (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (sh : Short Γ.toFrame (fun x => H (n x)))
    {i : ∀ x, h.AxisNo x} (ci : Calc Γ (fun x => (i x).val)) :
    Rotor (h.field d) (fun x =>
      (h.design d x).moduli.axisPhase (h.design d x).data.F (i x)) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  obtain ⟨cq,sq⟩ := h.modulus d (i:=i) ci
  have he (x) : (h.design d x).layout.N < 2^H (n x) := by
    have ht : 0<padding (n x) := Nat.pow_pos (by decide)
    have hl := Nat.mul_pos ht (h.design d x).layout.rankPos
    have hs : (h.design d x).layout.N ≤ (n x).sqrt :=
      (Nat.le_mul_of_pos_left _ hl).trans
        ((h.design d x).padOK.trans (h.ready x).resolution.2.1)
    exact hs.trans_lt (Boundary.power_height (H:=H (n x)) rfl)
  exact rotor_crt (E:=h.field d) (J:=h.AxisNo) (N:=fun x => (h.design d x).layout.N)
    (fun x => (h.design d x).moduli) (fun x => (h.design d x).data.F) i
    h.period ch sh he (h.root d) cq sq

end Setup

end BSV2.RAM.Gen
