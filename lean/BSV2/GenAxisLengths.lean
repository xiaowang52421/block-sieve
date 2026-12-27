import BSV2.GenAxisPower

/-! Uniform padding and sizing conditions for all the chosen primes. -/
namespace BSV2.RAM.Gen
open Polynomial AdjoinRoot Appendix.Gen.Emit Axis Supply Seed
variable {A B : Type} {Γ : Scope A} {Δ : Scope B} {f : B → A}
  {p d : ℕ} [hp : Fact p.Prime] {L n S : A → ℕ}

def auxK (p q : ℕ) := Nat.clog (base p) (2*q)
def tickCount (n : ℕ) := 1920*(ell n^3+1)+489

theorem auxK_bounds {n L q : ℕ} (p : ℕ) (hq : 5≤q) (hs : q≤L+1)
    (hl : Cost.Smooth n L) :
    auxK p q ≤ Nat.clog (base p) (6*(L+1)) ∧
    2*q ≤ base p^auxK p q ∧ base p^auxK p q < 6*q ∧
    1920*auxK p q+489 ≤ tickCount n := by
  let l := base p
  have h := Cost.radix_choice p
  have hl' : l=2 ∨ l=3 := h
  have h₀ : 1<l := by omega
  refine ⟨Nat.clog_mono_right _ (by omega),Nat.le_pow_clog h₀ _,?_,?_⟩
  · have h₁ := Nat.pow_pred_clog_lt_self l (by omega : 1<2*q)
    have h₂ : 0<Nat.clog l (2*q) := Nat.clog_pos h₀ (by omega)
    have h₃ := Nat.mul_lt_mul_of_pos_right h₁ (show 0<l by omega)
    rw [← pow_succ,← Nat.succ_eq_add_one,Nat.succ_pred_eq_of_pos h₂] at h₃
    exact h₃.trans_le (by have := Nat.mul_le_mul_left (2*q) (show l≤3 by omega); omega)
  have h₁ : auxK p q ≤ ell n^3+1 := by
    apply (Nat.clog_le_iff_le_pow h₀).mpr
    apply le_trans _ (Nat.pow_le_pow_left (show 2≤l from h₀) _)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (hs.trans hl.2.2)
  unfold tickCount
  omega

theorem Calc.auxK (p : ℕ) (c : Calc Γ S) (s : Short Γ.toFrame S) :
    Calc Γ (fun x => Gen.auxK p (S x)) :=
  (Calc.const (base p)).clog (fun _ => (base_bounds p).1)
    ((Calc.const 2).mul c) ((Bound.const 2).mul s)

end BSV2.RAM.Gen
