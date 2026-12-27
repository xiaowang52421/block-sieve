import BSV2.PolyTapeGenerate
import BSV2.LocalBudget

/-! For each prime power choose the invertible radix. The exponent in the gate bound is absolute and the command has no length-dependent advice. -/
namespace BSV2.Appendix.Product.Tape
open Finset ShortCost
variable {R : Type} [CommRing R] {U W q u l n c A k w i d : ℕ}
  {x y : ℕ → R} {X Y : Grid R}

theorem prime_power {p : ℕ} (hp : p.Prime) (d : ℕ) :
    Generated (p^(d+1)) := by
  have : Fact (1 < p^(d+1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) hp.one_lt⟩
  let : NeZero (p^(d+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  exact generate_of_unit (Cost.radix_choice p) (Cost.radix_unit d hp)

theorem short_multiply {p : ℕ} (hp : p.Prime) (d : ℕ) :
    ∃ (q : RAM.Cmd) (a : ℕ), ∀ U : ℕ, ∃ m,
      RAM.Cmd.Runs 0 (RAM.push 0 U) ((U+2)^a) ((U+2)^a) m q ∧
      let P := reconstructedPlan (b:=p^(d+1)) m
      P.Correct U ∧ Bilinear (R:=ZMod (p^(d+1))) (linearProduct U) P.cost ∧
        P.cost ≤ 2^67*U*(bits U)^34 := by
  obtain ⟨q,a,h⟩ := prime_power hp d
  refine ⟨q,a,fun U => ?_⟩
  obtain ⟨m,hr,hc,hg⟩ := h U
  exact ⟨m,hr,hc,hc.cost,hg⟩

end BSV2.Appendix.Product.Tape
