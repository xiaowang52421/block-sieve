import BSV2.RAMCRTSum

/-! The open liabilities are the uniform sparse row transforms in
both directions, including their construction and scheduling times. All
remaining stages, through CRT and the small-input program, are discharged. -/
namespace BSV2.RAM.Main
open Job
open Recovery (block context)
open Appendix.Gen.Emit
open Cost Filter
variable {b n S : ℕ}

open Asymptotics

theorem implements [NeZero b] {a : ℕ → ℕ} (h : ∀ i : Part b, Staged a i) :
    ∃ (d j : ℕ) (T : ℕ → ℕ) (c : Cmd), Budgeted a j T ∧ Recovery.Implements a b d T c :=
  CRT.complete (fun i => (h i).component)

theorem quarter_of_stages [NeZero b] (hb : 2≤b)
    (h : ∀ i : Part b, Staged (fun _ => 4) i) :
    ∃ (c k : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target (1/4) n * (ell n:ℝ)^k) := by
  obtain ⟨d,j,T,c,ht,hc⟩ := implements h
  obtain ⟨r,U,q,H⟩ := Recovery.quarter_of_main hb hc ht
  exact ⟨r,max 9 j,U,q,H⟩

theorem adaptive_of_stages [NeZero b] (hb : 2≤b) {A : Appendix.Gen.Machines b}
    (D : Appendix.Gen.Suite A)
    (h : ∀ i : Part b, Staged (den D.registry.spent) i) :
    ∃ (c : ℕ) (T : ℕ → ℕ) (q : Cmd), CorrectWithin b c T q ∧
      ∀ ε : ℝ, 0 < ε → (fun n => (T n:ℝ)) =o[atTop] goalRate ε := by
  obtain ⟨d,j,T,c,ht,hc⟩ := implements h
  exact Recovery.adaptive_of_main hb D hc ht

end BSV2.RAM.Main
