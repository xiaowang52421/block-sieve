import BSV2.MachineWorst
import BSV2.MachineBounds

/-! The exact worst stopping time for the two-input size interface. -/
namespace BSV2.RAM.Machine

open Lower AtResolution FiniteWords Cost Filter

noncomputable def worstAt (b K R : ℕ) (P : List Instr) (n S : ℕ) : ℕ :=
  sSup (stoppingTimes b K R P n [n,S])

variable {b K R : ℕ} {P : List Instr} {T : ℕ → ℕ → ℕ}

theorem ProgramAt.maximum (h : ProgramAt b K R P T) :
    ProgramAt b K R P (worstAt b K R P) ∧
    (∀ n S, PaperRange n S → worstAt b K R P n S ∈ stoppingTimes b K R P n [n,S]) ∧
    (∀ n S, PaperRange n S → worstAt b K R P n S ≤ T n S) := by
  refine ⟨⟨h.1,fun n S hs => (h.2 n S hs).maximum⟩,?_,?_⟩
  · exact fun n S hs => (h.2 n S hs).attained.1
  · exact fun n S hs => (h.2 n S hs).time_le (h.2 n S hs).attained.1

theorem Curve.maximum {α : ℝ} (h : Curve b α) :
    ∃ (K R k C : ℕ) (P : List Instr), ProgramAt b K R P (worstAt b K R P) ∧
      (∀ n S, PaperRange n S → worstAt b K R P n S ∈ stoppingTimes b K R P n [n,S]) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
        (worstAt b K R P n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
          ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k) := by
  obtain ⟨K,R,k,C,P,T,hp,ht⟩ := h
  obtain ⟨hw,ha,hb⟩ := hp.maximum
  refine ⟨K,R,k,C,P,hw,ha,?_⟩
  filter_upwards [ht] with n hn
  intro S hs
  exact (Nat.cast_le.mpr (hb n S hs)).trans (hn S hs)
end BSV2.RAM.Machine

