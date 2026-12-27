import BSV2.PaperSupply
import BSV2.UnitStepStandalone

/-! One compiled search for every modulus. The program takes n in one register, writes L at address zero, and leaves every other address zero. Its unit-step bound is subpower, uniformly for all prime-power components. -/
namespace BSV2.Paper
open RAM RAM.Machine RAM.Machine.UnitStep
open Cost Asymptotics Filter Topology
variable {b K R n S k : ℕ} {P : List Instr} {α : ℝ}

open Supply Real

def finder : Cmd := .store (.lit 0) tightFastDiscover

def searchSteps (n : ℕ) := 160*(3*tightSetupTime n)

theorem search_subpower {ε : ℝ} (hε : 0 < ε) :
    (fun n => (searchSteps n:ℝ)) =o[atTop] (fun n : ℕ => (n.sqrt:ℝ)^ε) := by
  simpa only [searchSteps,Nat.cast_mul,Nat.cast_ofNat] using
    ((setup_subpower hε).const_mul_left 3).const_mul_left 160

theorem search_units :
    ∃ K R, Fixed K R (compile finder) ∧
      (∀ n : ℕ, 0 < n → Output (compile finder) K R n [n] (searchSteps n)
        (write 0 0 (tightParameter n))) ∧
      ∀ b : ℕ, ∀ᶠ n : ℕ in atTop, let L := tightParameter n
        0 < L ∧ n.sqrt^4 < allPrimes L ∧ L < wordSize n K ∧
        logb 2 ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
        ∀ i : Part b, usable_for n L i := by
  obtain ⟨K,R,hK,hf,hout⟩ := UnitStep.standalone finder 3
  refine ⟨K,R,hf,fun n hn => ?_,fun b => ?_⟩
  · have hx := tight_fast_discover_ok 0 0 hn (Nat.le_sub_one_of_lt (word_fits n (by decide)))
    have ht : 0 < tightSetupTime n := by unfold tightSetupTime; omega
    exact hout n [n] _ _ (by simp) (by simp)
      ((Cmd.store_ok (Expr.lit_ok _ _ (Nat.zero_le _)) hx).mono (by omega))
  · filter_upwards [common_supply b] with n hs
    obtain ⟨hp,ha,hl,_,hr,hi⟩ := hs
    have hu := Expr.result_le (hr 0 0)
    have hw : wordSize n 3 ≤ wordSize n K :=
      Nat.pow_le_pow_right (by decide) (wordBits_mono n hK)
    have ht : 0 < wordSize n 3 := Nat.two_pow_pos _
    exact ⟨hp,ha,lt_of_le_of_lt hu (lt_of_lt_of_le (Nat.sub_lt ht (by decide)) hw),hl,hi⟩

end BSV2.Paper
