import BSV2.GenAxisOdd
import BSV2.GenGroupKit

/-! Apply the uniform short-axis construction to the actual prime
selection and the actual lifted root. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

namespace Setup
omit hp in
theorem clock (h : Setup Γ p n L S) : Calc Γ (fun x => tickCount (n x)) :=
  ((Calc.const 1920).mul ((h.ell.pow 3).add (.const 1))).add (.const 489)

set_option maxHeartbeats 600000 in
theorem kit (h : Setup Γ p n L S) (d : ℕ)
    (ch : Calc Γ (fun x => H (n x))) (sh : Short Γ.toFrame (fun x => H (n x)))
    (hl : ∀ x, 2^(3*BSV2.ell (n x)^8) ≤ (h.design d x).layout.N) :
    Bundle.Kit (h.field d) (fun x => (h.design 0 x).moduliList.length)
      (fun x => (h.design d x).layout.N) (fun x => L x+1) (fun x => tickCount (n x))
      (fun x => (h.design d x).moduli) (fun x => (h.design d x).data.F) := by
  let : Fact (1<p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.out.one_lt⟩
  refine ⟨h.list.length,h.list.small,
    fun x => (h.design d x).length_ge (h.ready x).smooth (hl x),
    fun x => (h.design d x).axis_le,h.small.add (.const 1),h.clock,
    fun _ => Nat.add_pos_right _ (by decide),?_⟩
  intro B Δ f t i ci
  let u := h.scope t
  let i' : ∀ y, u.AxisNo y := fun y => i y
  have ci' : Calc Δ (fun y => (i' y).val) := ci
  have r := u.axisPhase d (ch.scope t) (t.short sh) (i:=i') ci'
  have w := u.oddAxis d (ch.scope t) (t.short sh) (i:=i') ci'
  exact ⟨r.count,r.small,w⟩

end Setup

end BSV2.RAM.Gen
