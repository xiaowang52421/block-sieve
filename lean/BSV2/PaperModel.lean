import BSV2.UnitStepMain
import BSV2.LunaReachQuotientOrder
import BSV2.LunaSelectRealHeights

/-! The input conventions of the paper. Arbitrary arithmetic functions are represented solely by their quotient prefix sums. The machine sees no values outside these tables. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open FiniteWords

theorem parameters (hn : 0 < n) :
    n.sqrt = ⌊Real.sqrt (n:ℝ)⌋₊ ∧
    H n = ⌈Real.logb 2 ((n.sqrt:ℝ)+1)⌉₊ ∧
    ell n = 1+⌈Real.logb 2 (H n:ℝ)⌉₊ ∧
    2*n.sqrt-1 ≤ (quotients n).card ∧ (quotients n).card ≤ 2*n.sqrt := by
  obtain ⟨he,hl⟩ := real_heights hn
  exact ⟨nat_sqrt_eq_real_floor _,he,hl,(slots_lower n).trans_eq (slots_card n),
    quotient_card_le _⟩

theorem shapes (h : Solves b K R P) (n : ℕ) :
    Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2) ∧
    R < wordSize n K ∧ P.length < wordSize n K ∧
    ∀ i ∈ P, ∀ x ∈ i.fields, x < wordSize n K :=
  ⟨(h.1.1.2 n).1,(h.1.1.2 n).2,h.1.1.1.2 n⟩

theorem answers (h : Solves b K R P) (n : ℕ) (f g : ℕ → ZMod b) :
    (∃ w : Data (wordSize n K) R, Loaded [n] w ∧
      Stored w n 0 (pref f) ∧ Stored w n 1 (pref g)) ∧
    ∀ w : Data (wordSize n K) R, Loaded [n] w →
      Stored w n 0 (pref f) → Stored w n 1 (pref g) →
        ∃ t ≤ worstTime b K R P n, ∃ v,
          UnitStep.run t (enter (start P w)) = some (enter (stop P v)) ∧
          Stored v n 2 (goal f g) ∧
          ∀ t' v', UnitStep.run t' (enter (start P w)) = some (enter (stop P v')) → t'=t ∧ v'=v := by
  obtain ⟨he,ha⟩ := (h.2 n).2 f g
  exact ⟨he,fun w hw hf hg => ha w hw ⟨hf,hg⟩⟩

theorem attained (h : Solves b K R P) (n : ℕ) :
    IsGreatest (times b K R P n [n]) (worstTime b K R P n) :=
  (h.2 n).1

end BSV2.Paper
