import BSV2.PaperTransfer

/-! The two-register and one-register versions use the same body and polylogarithmic exponent. In both cases data are given solely by the quotient tables. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open AtResolution

def Variable (b : ℕ) (α : ℝ) (k : ℕ) (q : Cmd) : Prop :=
  let P := compile q
  ∃ K R C : ℕ, Fixed K R P ∧
    (∀ n S, PaperRange n S → TableSolvesAt b K R P n [n,S]) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (tableTime b K R P n [n,S]:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

theorem variable_of_profile {q : Cmd} (h : UnitStep.Profile b α k q) :
    Variable b α k q := by
  obtain ⟨K,R,C,⟨hf,hs⟩,ht⟩ := h
  refine ⟨K,R,C,hf,fun n S hr => inputs_equivalent.mp (hs n S hr),?_⟩
  filter_upwards [ht] with n hn
  intro S hr
  rw [tableTime_eq_time]
  exact hn S hr

theorem resolution (hb : 2 ≤ b) (hu : Main.GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) :
    ∃ (q : Cmd) (k : ℕ), Variable b α k q := by
  obtain ⟨q,k,h,_⟩ := variable_units hb hu hl hh
  exact ⟨q,k,variable_of_profile h⟩

theorem rational (hb : 2 ≤ b) (u : ℚ) (hu : Main.GeneratedKernels b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hh : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), Variable b (u:ℝ) k q ∧
      0 < d ∧ 4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧
      let P := compile (Rational.program a d q)
      ∃ K R C : ℕ, Fixed K R P ∧ (∀ n, TableSolvesAt b K R P n [n]) ∧
        ∀ᶠ n : ℕ in atTop, (T b K R P n:ℝ) ≤
          (C:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^(((u:ℝ)-1/2)/2)*(ell n:ℝ)^k := by
  obtain ⟨q,k,a,d,hp,hd,ha,he,K,R,C,hs,ht⟩ := rational_units hb u hu hl hh
  refine ⟨q,k,a,d,variable_of_profile hp,hd,ha,he,K,R,C,hs.1,hs.tables.2,?_⟩
  rw [time_eq,he]
  exact ht

end BSV2.Paper
