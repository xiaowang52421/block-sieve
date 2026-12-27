import BSV2.PaperAssemble
import BSV2.PaperDecay

/-! The successful stage is a finite maximum computed by the selector in the program. The exponential counter belongs to the verifier and is included in the cost. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Appendix.Gen Appendix.Gen.Emit

theorem selector {A : Machines b} (D : Suite A) (i : Part b) :
    let spent := D.slow.registry.spent
    let j := Cost.stage spent
    Tendsto j atTop atTop ∧ Denominator (fun n => 2*j n) (adaptive D.slow) ∧
    (∀ᶠ n in atTop, 3 ≤ j n ∧ 3^(j n) ≤ spent (j n) ∧ spent (j n) ≤ ell n) ∧
    Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop := by
  refine ⟨stage_to_top _,adaptive_den D.slow,?_,
    height_rpow_slow_pow _ ((stage_to_top _).eventually (eventually_ge_atTop 1))
      (D.stage_pow_le i)⟩
  filter_upwards [completed D.slow.registry.spent] with n hn
  exact ⟨hn.1,D.spent_slow i _,hn.2.2⟩

theorem uniform_algorithm (hb : 2 ≤ b) :
    ∃ (A : Machines b) (D : Suite A) (N c k : ℕ) (p : Cmd),
      let e := adaptive D.slow
      let spent := D.slow.registry.spent
      let j := Cost.stage spent
      let P := Machine.compile (guarded N b (Recovery.assemble e b p))
      let K := Machine.width b c P
      let R := Machine.slots P+1
      Solves b K R P ∧ (∀ n, (quotients n).card ≤ worstTime b K R P n) ∧
      Tendsto j atTop atTop ∧ Denominator (fun n => 2*j n) e ∧
      (∀ᶠ n in atTop, 3 ≤ j n ∧ 3^(j n) ≤ spent (j n) ∧ spent (j n) ≤ ell n) ∧
      Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop ∧
      Budgeted (fun n => 2*j n) k (worstTime b K R P) ∧
      NearLinear (worstTime b K R P) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨A⟩ := machines_exist b
  obtain ⟨D⟩ := suite_exists A
  obtain ⟨M⟩ := Bank.compilers A
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
  let i : Part b := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩⟩
  obtain ⟨hj,he,hj',hg⟩ := selector D i
  obtain ⟨N,c,k,p,hs,hl,ht⟩ := assemble hb he (Main.staged_adaptive D.slow M)
  exact ⟨A,D,N,c,k,p,hs,hl,hj,he,hj',hg,ht,decay hj hl ht⟩

end BSV2.Paper
