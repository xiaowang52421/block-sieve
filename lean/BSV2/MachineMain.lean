import BSV2.MachineProgram
import BSV2.LunaScaleSlowEndpoint

/-! The main estimates on actual finite-word instructions. Program, register count and word constant are all fixed before the input size. The adaptive program is also fixed before epsilon. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open Asymptotics Cost Filter
variable {b : ℕ} {α : ℝ}

theorem quarter (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (T : ℕ → ℕ), Program b K R P T ∧
      (fun n => (T n:ℝ)) =O[atTop]
        (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^(1/4:ℝ)*(ell n:ℝ)^k) ∧
      (fun n => (T n:ℝ)) =O[atTop]
        (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^(1/4:ℝ) *
          (1+Real.logb 2 (Real.logb 2 (n:ℝ)))^k) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,k,T,q,hq,ht⟩ := Main.quarter_word_ram hb
  have h : (fun n => ((40*T n:ℕ):ℝ)) =O[atTop]
      (fun n => Cost.target (1/4) n * (ell n:ℝ)^k) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht.const_mul_left 40
  exact ⟨_,_,k,_,_,program (correctWithin_iff_tablesWithin.mp hq),h,
    h.trans (literal_classical k)⟩

theorem single (hb : 2 ≤ b) :
    ∃ (K R k : ℕ) (P : List Instr) (T j : ℕ → ℕ),
      Program b K R P T ∧ Tendsto j atTop atTop ∧
      (∀ᶠ n in atTop, 2^(j n) ≤ ell n) ∧
      (∀ᶠ n in atTop, j n ≤ Nat.log 2 (ell n)) ∧
      Tendsto (fun n => (H n:ℝ)^(1/(2*(j n:ℝ)):ℝ)) atTop atTop ∧
      Budgeted (fun n => 2*j n) k T ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) ∧
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨c,k,T,q,j,_,hq,hj,_,ht,hg,he,hl⟩ := Main.slow_word_ram_height hb
  have hd : Tendsto (fun n => 2*j n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ (by decide : 0<2)) hj
  have hh := ht.scale 40
  refine ⟨_,_,k,_,_,j,program (correctWithin_iff_tablesWithin.mp hq),hj,he,hl,hg,hh,?_⟩
  intro ε hε
  have hr := hh.subpower hd hε
  exact ⟨hr,hr.trans_isBigO (goalRate_compare_rev hε)⟩

theorem subpower (hb : 2 ≤ b) :
    ∃ (K R : ℕ) (P : List Instr) (T : ℕ → ℕ), Program b K R P T ∧
      ∀ ε : ℝ, 0 < ε →
        (fun n => (T n:ℝ)) =o[atTop] (fun n : ℕ => Real.sqrt n * (Real.logb 2 n)^ε) := by
  obtain ⟨K,R,_,P,T,_,h,_,_,_,_,_,ht⟩ := single hb
  exact ⟨K,R,P,T,h,fun ε hε => (ht ε hε).1⟩

theorem main_bound (hb : 2 ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ (K R : ℕ) (P : List Instr) (T : ℕ → ℕ), Program b K R P T ∧
      (fun n => (T n:ℝ)) =O[atTop] (fun n : ℕ => (n.sqrt:ℝ)*(H n:ℝ)^ε) := by
  obtain ⟨K,R,_,P,T,_,h,_,_,_,_,_,ht⟩ := single hb
  exact ⟨K,R,P,T,h,(ht ε he).2.isBigO⟩

end BSV2.RAM.Machine
