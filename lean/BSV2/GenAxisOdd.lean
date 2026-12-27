import BSV2.GenAxisLengths
import BSV2.GenAxisRoot

/-! Generate the short transform for an actual prime of the chosen
prefix. The common clock is independent of the prime being processed. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

theorem Rotor.padOdd {b : ℕ} [Fact (1<b)] {Q : A → (ZMod b)[X]} {E : Ext Γ Q}
    {q m k : A → ℕ} {l : ℕ}
    {Z : ∀ x, Phase (AdjoinRoot (Q x)) (q x)}
    {Y : ∀ x, Phase (AdjoinRoot (Q x)) (m x)}
    (a : Rotor E Z) (u : Rotor E Y) (e : UnitOps E) (hl : l=2 ∨ l=3)
    (ck : Calc Γ k) (hm : ∀ x, m x=l^k x)
    (ho : ∀ x, q x%2=1) (hs : ∀ x, 2*q x≤m x) (ht : ∀ x, m x<6*q x)
    (le : ∀ x, 1920*k x+489 ≤ tickCount (n x)) :
    Room a.book E (fun x => tickCount (n x)) (fun x => 16*q x)
      (fun x => (Z x).forwardMatrix.mulVec) :=
  (a.odd u e hl ck hm ho hs ht).grow le (((Calc.const 1920).mul ck).add (.const 489))

namespace Setup
set_option maxHeartbeats 520000 in

theorem oddAxis (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (sh : Short Γ.toFrame (fun x => H (n x)))
    {i : ∀ x, h.AxisNo x} (ci : Calc Γ (fun x => (i x).val)) :
    let Z := fun x => (h.design d x).moduli.axisPhase (h.design d x).data.F (i x)
    let a := h.axisPhase d ch sh (i:=i) ci
    Room a.book (h.field d) (fun x => tickCount (n x))
      (fun x => 16*(h.design d x).moduli.q (i x)) (fun x => (Z x).forwardMatrix.mulVec) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  intro Z a
  let q x := (h.design d x).moduli.q (i x)
  have large x : 5≤q x := (h.design d x).moduli.large (i x)
  have r x := auxK_bounds p (large x) ((h.design d x).axis_le (i x)) (h.ready x).smooth
  have odd x : q x%2=1 := ((h.design d x).moduli.prime (i x)).eq_two_or_odd.resolve_left
    (show q x≠2 by have := large x; omega)
  have ck := a.count.auxK p a.small
  have b := h.powerPhase d ck (fun x => (r x).1)
  exact Rotor.padOdd (E:=h.field d) (Z:=Z) (q:=q)
    (m:=fun x => base p ^ auxK p (q x)) (n:=n)
    a b (h.unitOps d) (Cost.radix_choice p) ck (fun _ => rfl) odd
    (fun x => (r x).2.1) (fun x => (r x).2.2.1) (fun x => (r x).2.2.2)

end Setup

end BSV2.RAM.Gen
