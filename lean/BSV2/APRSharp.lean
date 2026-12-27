import BSV2.APRSupply

/-! Sharpening the supply bound by averaging over subproducts. Only positive real parts of nonprincipal twists are charged. The principal character is excluded even at level one. -/
namespace BSV2.Primes
open Finset Real Chebyshev Filter Cost
noncomputable section
open scoped Classical
variable {X W Y Q D c h b t : ℕ}

def plusTwist (X : ℕ) {c : ℕ} (χ : Char c) : ℝ := max 0 (twisted X χ)

def overrun (X W : ℕ) : ℝ := ∑ χ ∈ nonprincipal W, plusTwist X χ

def primary (c : ℕ) := (nonprincipal c).filter DirichletCharacter.IsPrimitive

def bill (X c : ℕ) : ℝ := ∑ χ ∈ primary c, plusTwist X χ

def tailBill (X Y D : ℕ) : ℝ := ∑ c ∈ D.divisors, if Y < c then bill X c else 0

def MeanBound : Prop :=
  ∃ C : ℕ, ∀ X W h : ℕ, X = 2^h → 2 ≤ X → 0 < W → W^6 ≤ X →
    (∑ c ∈ Icc 1 W, bill X c) ≤ (C:ℝ) * X * ((h:ℝ)+1)^3

def cutoff (t : ℕ) := 2^(24*bits t^2)
def height (t : ℕ) := 12*span t

theorem plusTwist_nonneg (X : ℕ) (χ : Char c) : 0 ≤ plusTwist X χ := le_max_left .. 
theorem bill_nonneg (X c : ℕ) : 0 ≤ bill X c :=
  sum_nonneg fun _ _ => plusTwist_nonneg .. 
theorem tailBill_nonneg (X Y D : ℕ) : 0 ≤ tailBill X Y D :=
  sum_nonneg fun _ _ => by split; exact bill_nonneg ..; exact le_rfl

end

end BSV2.Primes
