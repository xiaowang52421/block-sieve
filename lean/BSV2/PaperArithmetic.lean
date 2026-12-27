import BSV2.PaperDiscoveryUnit
import BSV2.RAMDiscover

/-! The search used in the convolution code and the independent subpower search return exactly the same integer. The first allows a linear-in-m startup, the second includes a faster integer square root. -/
namespace BSV2.Paper
open RAM Supply Cost Filter
variable {b p n L q S d : ℕ}

open Real RAM.Machine

theorem discovery (b : ℕ) :
    ∀ᶠ n : ℕ in atTop, let L := parameter n
      Smooth n L ∧ 0 < L ∧ n.sqrt^4 < allPrimes L ∧
      logb 2 ((L:ℝ)+1) ≤ 224*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      logb 2 (tightSetupTime n:ℝ) ≤ 800*(ell n:ℝ)*logb 2 ((ell n:ℝ)+1) ∧
      (∀ m s : Mem, Expr.Runs m (push s n) (wordSize n 3-1) (32*n.sqrt) L discover) ∧
      (∀ m s : Mem, Expr.Runs m (push s n) (wordSize n 3-1)
        (tightSetupTime n) L tightFastDiscover) ∧
      ∀ i : Part b, usable_for n L i := by
  filter_upwards [common_supply b,uniform_discovery] with n hs hd
  obtain ⟨hp,ht,hl,hc,hr,hi⟩ := hs
  exact ⟨hd.1,hp,ht,hl,hc,hd.2,hr,hi⟩

theorem discovery_machine :
    ∃ K R, UnitStep.Fixed K R (compile finder) ∧
      ∀ n : ℕ, 0 < n → UnitStep.Output (compile finder) K R n [n] (searchSteps n)
        (write 0 0 (parameter n)) := by
  obtain ⟨K,R,hf,ho,_⟩ := search_units
  exact ⟨K,R,hf,ho⟩

end BSV2.Paper
