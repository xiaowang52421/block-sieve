import BSV2.GenUnitOps
import BSV2.GenUsable

/-! Bounded trial division for the short order of an auxiliary evaluation point. -/
namespace BSV2.RAM.Gen
open Appendix.Gen.Emit Seed
variable {X Y : Type} {Γ : Scope X} {Δ : Scope Y} {f : Y → X}
variable {n m : X → ℕ} {p d s u : ℕ} [hp : Fact p.Prime]

theorem first_divisor {a : ℕ} (ha : 0<a) :
    locate a (fun j => 1<j ∧ j ∣ a) = a.minFac := by
  let P (j : ℕ) := 1<j ∧ j ∣ a
  have hb := locate_bound a P
  apply le_antisymm
  · by_cases e : a=1
    · subst a
      rw [Nat.minFac_one]
      exact hb
    rcases (Nat.minFac_le ha).eq_or_lt with h | h
    · exact hb.trans_eq h.symm
    exact locate_le h ⟨(Nat.minFac_prime e).one_lt,Nat.minFac_dvd _⟩
  rcases hb.eq_or_lt with h | h
  · exact (Nat.minFac_le ha).trans_eq h.symm
  exact Nat.minFac_le_of_dvd (locate_lt h).1 (locate_lt h).2

theorem Calc.smallest (c : Calc Γ n) (h : Short Γ.toFrame n) (hn : ∀ x, 0<n x) :
    Calc Γ (fun x => (n x).minFac) := by
  apply Calc.congr (c.locate (P:=fun x j => 1<j ∧ j ∣ n x) h ?_) (fun x => first_divisor (hn x))
  intro Y Δ f t i ci _
  exact ((Calc.const 1).less ci).and (ci.dvd (c.scope t))

def residueAfter (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => let r := residueAfter a i; r/r.minFac

theorem residue_bounds {a : ℕ} (ha : 0<a) (i : ℕ) :
    0<residueAfter a i ∧ residueAfter a i ≤ a := by
  induction i with
  | zero => exact ⟨ha,le_rfl⟩
  | succ i h =>
    exact ⟨Nat.div_pos (Nat.minFac_le h.1) (Nat.minFac_pos _),
      (Nat.div_le_self ..).trans h.2⟩

end BSV2.RAM.Gen
