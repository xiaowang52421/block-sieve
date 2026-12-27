import BSV2.ResolutionPaper
import BSV2.LunaEdgesInputSProgram
import BSV2.LunaEdgesInputSFiniteRegs

/-! Use a single size test before running the supplied-resolution prefix and main program. This also covers all of the small inputs in the paper's interval. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

variable {p : Cmd}

theorem paper_steady [NeZero b] (hb : 2 ≤ b) (hp : Implements b d T p) :
    PaperSteady b (50+d) (total T) (assemble b p) := by
  filter_upwards [assemble_ok hb hp,paperRange_resolution] with n hn hr
  intro S hs f g m s hi
  obtain ⟨w,H,hw⟩ := hn S (hr S hs) f g m s hi
  exact ⟨w,H.expand (Nat.le_sub_one_of_lt (word_fits n (by omega : 0<50+d))),hw⟩

theorem guarded_total (ht : Budget α k T) (N : ℕ) :
    Budget α (max 9 k) (guardTime N (total T)) := by
  apply ((overhead_budget α).add ht).mono
  filter_upwards [eventually_ge_atTop N] with n hn
  intro S _
  rw [guardTime,ite_eq_right (not_lt.mpr hn)]
  unfold total
  omega

theorem explicit_guard [NeZero b] (hb : 2 ≤ b) (hp : Implements b d T p)
    (ht : Budget α k T) :
    ∃ N, FinitePaperSolves b (factor N b (50+d)+b+8) (guardTime N (total T))
      (guarded N b (assemble b p)) ∧
      PaperBudget α (max 9 k) (guardTime N (total T)) := by
  obtain ⟨N,hN⟩ := (paper_steady hb hp).complete
  exact ⟨N,paperSolves_finite hN,(guarded_total ht N).paper⟩

theorem paper_of_main [NeZero b] (hb : 2 ≤ b) (hp : Implements b d T p)
    (ht : Budget α k T) : PaperBound b α := by
  obtain ⟨N,hN,hh⟩ := explicit_guard hb hp ht
  obtain ⟨C,hC⟩ := hh.terms
  exact ⟨_,max 9 k,C,_,_,hN,hC⟩

end BSV2.RAM.AtResolution
