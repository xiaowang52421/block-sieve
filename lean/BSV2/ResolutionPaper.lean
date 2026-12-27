import BSV2.LunaEdgesInputSFinitePaperBudget

/-! The bound in the paper, with a single guard, word exponent, time exponent and program chosen outside both n and S. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

def PaperBound (b : ℕ) (α : ℝ) :=
  ∃ (c k C : ℕ) (T : ℕ → ℕ → ℕ) (q : Cmd), FinitePaperSolves b c T q ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

theorem PaperBudget.terms (h : PaperBudget α k T) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C*2,?_⟩
  filter_upwards [hC,paperRange_resolution] with n hn hr
  intro S hs
  refine (hn S hs).trans ?_
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (inputAmount_le_terms (α:=α) (hr S hs)) (Nat.cast_nonneg (α:=ℝ) C))
    (by positivity : (0:ℝ) ≤ (ell n:ℝ)^k)
  refine he.trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem paper_of_solves [NeZero b] {c : ℕ} {q : Cmd} (h : Solves b c T q)
    (ht : Budget α k T) : PaperBound b α := by
  obtain ⟨N,hN,hb⟩ := h.paper_finite_budget ht
  obtain ⟨C,hC⟩ := hb.terms
  exact ⟨_,k,C,_,_,hN,hC⟩

end BSV2.RAM.AtResolution
