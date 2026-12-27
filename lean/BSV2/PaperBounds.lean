import BSV2.PaperClassical
import BSV2.PaperAdaptive
import BSV2.PaperTables

/-! Both results in the table-only input convention. The time is the maximum of stopping times over all legal initial memories. No correctness test is used when forming this maximum. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

noncomputable abbrev T (b K R : ℕ) (P : List Instr) (n : ℕ) :=
  tableTime b K R P n [n]

theorem time_eq (b K R : ℕ) (P : List Instr) : T b K R P = worstTime b K R P :=
  funext fun n => (worstTime_eq_tableTime b K R P n).symm

theorem quarter (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr),
      Fixed K R P ∧ (∀ n, TableSolvesAt b K R P n [n]) ∧
      (fun n => (T b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  obtain ⟨_,_,k,_,hs,_,_,ht⟩ := classical_algorithm hb
  refine ⟨_,_,k,_,hs.1,hs.tables.2,?_⟩
  rw [time_eq]
  exact ht

theorem single (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (j : ℕ → ℕ),
      Fixed K R P ∧ (∀ n, TableSolvesAt b K R P n [n]) ∧
      (∀ n, (quotients n).card ≤ T b K R P n) ∧
      Tendsto j atTop atTop ∧ (∀ᶠ n in atTop, 3 ≤ j n ∧ 3^(j n) ≤ ell n) ∧
      (∃ C : ℕ, ∀ᶠ n in atTop, (T b K R P n:ℝ) ≤
        C*((n.sqrt:ℝ)*(H n:ℝ)^(1/(2*(j n:ℝ)):ℝ))*(ell n:ℝ)^k) ∧
      NearLinear (T b K R P) := by
  obtain ⟨_,_,_,_,k,_,hs,hl,hj,_,hp,_,⟨C,hC⟩,ht⟩ := uniform_algorithm hb
  refine ⟨_,_,k,_,_,hs.1,hs.tables.2,?_,hj,?_,⟨C,?_⟩,?_⟩
  · rw [time_eq]
    exact hl
  · exact hp.mono fun n hn => ⟨hn.1,hn.2.1.trans hn.2.2⟩
  · rw [time_eq]
    simpa only [rateScale,Nat.cast_mul,Nat.cast_ofNat] using hC
  · rwa [time_eq]

theorem main (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr), Fixed K R P ∧
      (∀ n, TableSolvesAt b K R P n [n]) ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T b K R P n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,_,P,_,hf,hs,_,_,_,_,ht⟩ := single hb
  exact ⟨K,R,P,hf,hs,fun ε he => (ht.1 ε he).2.isBigO⟩

end BSV2.Paper
