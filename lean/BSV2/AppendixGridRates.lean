import BSV2.AppendixGridLaunch

/-!
The fixed modulus is chosen before the instance size. The coefficients
below cover all CRT components, both traversal directions, permutation,
runtime calls and every grid size. A fixed extra charge per nonempty
coordinate/address pair may also be absorbed.
-/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}
variable [∀ i, DecidableEq (I i)]
open Expr
variable {o : ℕ} {x y : Address I}
open Cost Filter
attribute [local instance] Bank.part_ne
variable {E : Type} [CommRing E]
variable {S₀ : ℕ} {M : Machines b} {U : Suite M} {q : Part b}
variable {J : Finset (Fin G)} {S : Finset (Address I)} {C₀ l r₀ : ℕ} {α : ℝ}

theorem coefficients (b r₀ : ℕ) : ∀ᶠ n in atTop,
    Bank.fixedConstant b+135+r₀ ≤ ell n^2 ∧
    Bank.fixedConstant b*ell n+135+r₀ ≤ ell n^2 := by
  filter_upwards [ell_to_top.eventually
    (eventually_ge_atTop (Bank.fixedConstant b+135+r₀))] with n hn
  have h : 1 ≤ ell n := by omega
  have h₁ := Nat.mul_le_mul_right (ell n) hn
  constructor <;> nlinarith only [hn,h,h₁]

theorem classical_rate (q : Part b) (k : ℕ)
    (h : Bank.fixedConstant b+135 ≤ ell n^2)
    (C : Radix.Letters I) (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    charge (Bank.standard (Part.modulus q) 0 k) (Layout.restrictTo C Q hs) e ≤
      8+denseCap e (ell n) 2 1 S.card J.card :=
  partial_cap (Bank.standard_uniform q 0 k) (by norm_num) h C Q e hs

theorem rapid_rate (q : Part b) (hc : Bank.Cache U n S₀ t m) (he : 1 ≤ ell n)
    (h : Bank.fixedConstant b*ell n+135 ≤ ell n^2)
    (C : Radix.Letters I) (Q : Pairs I) (e : ℕ) (hs : eligible S J) :
    charge (Bank.optimized U q n S₀ t) (Layout.restrictTo C Q hs) e ≤
      8+denseCap e (ell n) 2 (stageRate (stage U.registry.spent n)) S.card J.card := by
  have ha := (stage_range (Bank.Book.stage (hc.pages q))).1
  exact partial_cap (hc.uniform q he) (by linarith) h C Q e hs

theorem uniform_rates (b : ℕ) : ∀ᶠ n in atTop, ∀ (q : Part b)
    (G : ℕ) (I : Fin G → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (C : Radix.Letters I) (Q : Pairs I) (e : ℕ)
    {J : Finset (Fin G)} {S : Finset (Address I)} (hs : eligible S J),
    (∀ k, charge (Bank.standard (Part.modulus q) 0 k) (Layout.restrictTo C Q hs) e ≤
      8+denseCap e (ell n) 2 1 S.card J.card) ∧
    ∀ {M : Machines b} (U : Suite M) {S₀ t m}, Bank.Cache U n S₀ t m →
      charge (Bank.optimized U q n S₀ t) (Layout.restrictTo C Q hs) e ≤
        8+denseCap e (ell n) 2 (stageRate (stage U.registry.spent n)) S.card J.card := by
  filter_upwards [coefficients b 0,ell_to_top.eventually (eventually_ge_atTop 1)] with n hn he
  intro q G I _ _ C Q e J S hs
  exact ⟨fun k => classical_rate q k hn.1 C Q e hs,
    fun {_} _ {_ _ _} hc => rapid_rate q hc he hn.2 C Q e hs⟩

end BSV2.Appendix.Gen.Emit.Grid
