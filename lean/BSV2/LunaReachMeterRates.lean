import BSV2.MeterMain
import BSV2.LunaMovesMachineRate
import BSV2.MachineProfile

/-! The conditional transfer and balancing estimates for attained
primitive work, including the two-parameter resolution curve. -/
namespace BSV2.RAM.Machine.MeterRate
open Cost Filter Asymptotics Real BSV2.RAM.Main AtResolution Lower
variable {b k : ℕ} {α : ℝ} {q : Cmd}

theorem transfer_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), RunsProblem b K R P ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target (α-1/2) n*(ell n:ℝ)^k) ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(α-1/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,h₁,h₂⟩ := RuntimeRate.transfer_bound hb hu hl hh
  have hr := h.runs hb
  exact ⟨K,R,k,P,hr,hr.rate.trans h₁,hr.rate.trans h₂⟩

theorem balance_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (K R k : ℕ) (P : List Instr), RunsProblem b K R P ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Cost.target ((α-1/2)/2) n*(ell n:ℝ)^k) ∧
      (fun n => (totalWork b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^((α-1/2)/2) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨K,R,k,P,h,h₁,h₂⟩ := RuntimeRate.balance_bound hb hu hl hh
  have hr := h.runs hb
  exact ⟨K,R,k,P,hr,hr.rate.trans h₁,hr.rate.trans h₂⟩

/-- The same compiled program and word size work for every supplied
resolution. The maximum and the primitive work are both attained. -/
theorem ResolutionProfile.meter (h : ResolutionProfile b α k q) (hb : 2 ≤ b) :
    ∃ (K R C : ℕ) (P : List Instr), P = compile q ∧ Size K R P ∧
      (∀ n S, PaperRange n S → AnswerCost b K R P n [n,S] ∧
        worstAt b K R P n S ≤ work b K R P n [n,S] ∧
        work b K R P n [n,S] ≤ 4*worstAt b K R P n S) ∧
      ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
        (work b K R P n [n,S]:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
          ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k) := by
  obtain ⟨K,R,C,hp,_,ht⟩ := h
  have hc n S (hs : PaperRange n S) := (hp.2 n S hs).primitive_cost hb
  refine ⟨K,R,4*C,compile q,rfl,hp.1,?_,?_⟩
  · intro n S hs
    exact ⟨(hp.2 n S hs).by_cost hb,(hc n S hs).2⟩
  · filter_upwards [ht] with n hn
    intro S hs
    have hu : (work b K R (compile q) n [n,S]:ℝ) ≤
        4*(worstAt b K R (compile q) n S:ℝ) := by
      exact_mod_cast (hc n S hs).2.2
    calc
      _ ≤ 4*(worstAt b K R (compile q) n S:ℝ) := hu
      _ ≤ 4*((C:ℝ)*((n.sqrt:ℝ) +
          ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)) :=
        mul_le_mul_of_nonneg_left (hn S hs) (by norm_num)
      _ = _ := by push_cast; ring

end BSV2.RAM.Machine.MeterRate
