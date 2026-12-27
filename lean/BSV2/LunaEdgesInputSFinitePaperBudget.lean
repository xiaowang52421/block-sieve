import BSV2.LunaEdgesInputSFinitePaper
import BSV2.LunaRateInputSBudget

/-! Fixed cutoffs and a constant guard do not change the asymptotic budget. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {k b c N : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}

def PaperBudget (α : ℝ) (k : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
    (T n S : ℝ) ≤ (C:ℝ) * inputAmount n S α * (ell n : ℝ)^k

theorem Budget.paper (h : Budget α k T) : PaperBudget α k T := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hC,paperRange_resolution] with n hn hr
  intro S hs
  exact hn S (hr S hs)

theorem Budget.guarded (h : Budget α k T) (N : ℕ) : Budget α k (guardTime N T) := by
  have h4 : Budget α 0 (fun _ _ => 4) := Budget.linear α 4
    (Eventually.of_forall fun n _ _ => by omega)
  have hh := h4.add h
  rw [Nat.zero_max] at hh
  apply hh.mono
  filter_upwards [eventually_ge_atTop N] with n hn
  intro S _
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]

theorem Solves.paper_finite_budget [NeZero b] (h : Solves b c T q) (ht : Budget α k T) :
    ∃ N, FinitePaperSolves b (factor N b c+b+8) (guardTime N T) (guarded N b q) ∧
      PaperBudget α k (guardTime N T) := by
  obtain ⟨N,hN⟩ := h.paper
  exact ⟨N,paperSolves_finite hN,((ht.guarded N).paper)⟩

end BSV2.RAM.AtResolution
