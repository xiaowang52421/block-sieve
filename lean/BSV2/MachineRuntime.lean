import BSV2.MachineWorst

/-! Both asymptotic bounds for the attained worst-case stopping time of fixed bit-vector programs. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open Asymptotics Cost Filter
variable {b : ℕ} {α : ℝ}

def Exact (b K R : ℕ) (P : List Instr) :=
  Program b K R P (worst b K R P) ∧
    ∀ n, worst b K R P n ∈ stoppingTimes b K R P n [n]

theorem worst_quarter (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr), Exact b K R P ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (worst b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,T,h,ha,hb'⟩ := quarter hb
  obtain ⟨hc,hm,_⟩ := h.maximum
  exact ⟨K,R,k,P,⟨hc,hm⟩,h.worst_cost.trans ha,h.worst_cost.trans hb'⟩

theorem worst_subpower (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), Exact b K R P ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (worst b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (worst b K R P n:ℝ)) =o[atTop]
          (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,_,P,T,_,h,_,_,_,_,_,ht⟩ := single hb
  obtain ⟨hc,hm,_⟩ := h.maximum
  exact ⟨K,R,P,⟨hc,hm⟩,fun ε hε =>
    ⟨h.worst_cost.trans_isLittleO (ht ε hε).1,h.worst_cost.trans_isLittleO (ht ε hε).2⟩⟩

end BSV2.RAM.Machine
