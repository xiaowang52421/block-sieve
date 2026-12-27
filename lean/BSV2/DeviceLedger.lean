import BSV2.PreparationCost

/-! The finite mixed cost schedule. The packed calls count memory transfers.
Boundary.total counts the visits and short operations of the window algorithm.
Polynomial construction terms are allowances for the indicated static objects.
No assertion here identifies the schedule with the running time of a RAM. -/
namespace BSV2.Cost
open Finset Wave Short Supply
open Boundary (slotBits)
variable {p d n L S t c k K b : ℕ} {α : ℝ} {D : Design p d n L S} {T : Labels n S}

def scans (n S : ℕ) :=
  16*(quotients n).card + 512*S + 40*n.sqrt

theorem scans_le (hs : Resolution n S) : scans n S ≤ 584*n.sqrt := by
  unfold scans
  have := hs.2.1
  have := quotient_card_le n
  omega

/-- A shared exponent may be used for many different prime powers. -/
structure Ceiling (b t k : ℕ) : Prop where
  scan : 584 ≤ k
  heavy : 80*(sparseExponent t+1) ≤ k+1
  swap : 101376*slotBits b ≤ k+1
  freq : freqCoeff b ≤ k+1
  boundary : Boundary.factor b 16000 ≤ k+1

def need (b t : ℕ) :=
  584 + 80*(sparseExponent t+1) + 101376*slotBits b + freqCoeff b + Boundary.factor b 16000

theorem ceiling_of_need (h : need b t ≤ k) : Ceiling b t k := by
  unfold need at h
  constructor <;> omega

namespace Device
variable (M : Device D T)

/-- The final term uses the same radix and 16000 coefficient as the
short polynomial program. c is the allowed generator exponent. -/
noncomputable def schedule (t c : ℕ) (α : ℝ) : Counts where
  scan := scans n S
  build := M.smallBuild c
  generate := M.longBuild t c α
  transform := M.program.byLayer
  swap := changeAxis D (p^(d+1))
  localOps := M.program.localTraffic
  outside := boundaryAllowance n S (p^(d+1)) (base p) 16000 c (radix_choice p)

theorem schedule_total (t c : ℕ) (α : ℝ) :
    (M.schedule t c α).total n = scans n S + M.smallBuild c + M.longBuild t c α +
    M.program.moves + changeAxis D (p^(d+1)) +
    boundaryAllowance n S (p^(d+1)) (base p) 16000 c (radix_choice p) := by
  simp only [Counts.total,schedule,Program.moves,M.program.combine_layers]
  ac_rfl

theorem schedule_fits (h : M.Bounds t c (sparseExponent t) α) (hl : Smooth n L)
    (hs : Resolution n S) (hb : Ready n (p^(d+1)) t K)
    (hN : H n ≤ D.layout.N) (hw : 8*slotBits (p^(d+1)) ≤ H n)
    (hc : Ceiling (p^(d+1)) t k) (hcut : Boundary.cutoff (p^(d+1)) c ≤ n) :
    Fits D α k (prepPower t c) (M.schedule t c α) := by
  have ha := hc.scan
  have hh := hc.heavy
  have hH := hb.capacity.trans hb.short
  refine ⟨(scans_le hs).trans (Nat.mul_le_mul_right _ (load_linear _ (by omega))),
    M.small_le h hl hb.short hb.constant hH,M.long_le h hH,
    M.transform_le h (by omega) hh,?_,M.products_le h hl hb.modulus hN (by omega) hc.freq,
    boundary_fits hb.modulus (radix_choice p) hcut hs (by omega) hc.boundary⟩
  apply (changeAxis_le D hb.modulus hw hN).trans
  have he := absorb_load n hc.swap (show 1 ≤ k by omega)
  rw [pow_one] at he
  exact Nat.mul_le_mul_right _ he

end Device
end BSV2.Cost
