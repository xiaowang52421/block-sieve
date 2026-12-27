import BSV2.MeterWorst
import BSV2.LunaScaleMachineSlowCompiled

/-! Both principal bounds for attained primitive work, including the actual branches inside the finite-word instructions. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

open Asymptotics Cost Filter

noncomputable abbrev totalWork (b K R : ℕ) (P : List Instr) (n : ℕ) := work b K R P n [n]

def RunsProblem (b K R : ℕ) (P : List Instr) :=
  Solution b K R P ∧ ∀ n, AnswerCost b K R P n [n] ∧
    worst b K R P n ≤ totalWork b K R P n ∧ totalWork b K R P n ≤ 4*worst b K R P n

theorem Exact.runs (h : Exact b K R P) (hb : 2 ≤ b) : RunsProblem b K R P :=
  ⟨h.solution hb,fun n => ⟨(h.1.2 n).by_cost hb,((h.1.2 n).primitive_cost hb).2⟩⟩

theorem RunsProblem.rate (h : RunsProblem b K R P) :
    (fun n => (totalWork b K R P n:ℝ)) =O[atTop] (fun n => (worst b K R P n:ℝ)) := by
  apply IsBigO.of_bound 4
  filter_upwards [] with n
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  exact_mod_cast (h.2 n).2.2

theorem classical_time (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr), RunsProblem b K R P ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,h₁,h₂⟩ := worst_quarter hb
  have H := h.runs hb
  exact ⟨K,R,k,P,H,H.rate.trans h₁,H.rate.trans h₂⟩

theorem uniform_time (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (j : ℕ → ℕ), RunsProblem b K R P ∧
      Tendsto j atTop atTop ∧ (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      Budgeted (fun n => 2*j n) k (totalWork b K R P) ∧
      Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (totalWork b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (totalWork b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,k,P,_,j,_,h,_,hj,_,ht,hp,_,hg,hε⟩ := slow_exact hb
  have H := h.runs hb
  refine ⟨K,R,k,P,j,H,hj,hp,(ht.scale 4).mono (Eventually.of_forall fun n => (H.2 n).2.2),hg,?_⟩
  exact fun ε he => ⟨H.rate.trans_isLittleO (hε ε he).1,H.rate.trans_isLittleO (hε ε he).2⟩

theorem main_time (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), RunsProblem b K R P ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (totalWork b K R P n:ℝ)) =O[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,_,P,_,h,_,_,_,_,ht⟩ := uniform_time hb
  exact ⟨K,R,P,h,fun ε he => (ht ε he).2.isBigO⟩

end BSV2.RAM.Machine
