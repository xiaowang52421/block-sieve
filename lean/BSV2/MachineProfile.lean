import BSV2.LunaSectionMachineCurve
import BSV2.MachineRuntime
import BSV2.ResolutionAssemble

/-! One underlying command for every supplied resolution and every representation of the rational balancing exponent. All rates refer to attained machine stopping times. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open Asymptotics Cost Filter
variable {b : ℕ} {α : ℝ}
open AtResolution

def ResolutionProfile (b : ℕ) (α : ℝ) (k : ℕ) (q : Cmd) :=
  ∃ K R C : ℕ, ProgramAt b K R (compile q) (worstAt b K R (compile q)) ∧
    (∀ n S, PaperRange n S →
      worstAt b K R (compile q) n S ∈ stoppingTimes b K R (compile q) n [n,S]) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (worstAt b K R (compile q) n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

def Selected (b a d k : ℕ) (q : Cmd) :=
  let P := compile (Rational.program a d q)
  ∃ K R C : ℕ, Exact b K R P ∧
    ∀ᶠ n : ℕ in atTop, (worst b K R P n:ℝ) ≤
      (C:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k

def Linked (b : ℕ) (α : ℝ) : Prop :=
  ∃ (q : Cmd) (k : ℕ), ResolutionProfile b α k q ∧
    ∀ a d : ℕ, 0 < d → 4*a ≤ d → α = 1/2+2*((a:ℝ)/d) → Selected b a d k q

variable [NeZero b] {c : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}

theorem profile_of_solves (h : PaperSolves b c T q) (ht : PaperBudget α k T) :
    ResolutionProfile b α k q := by
  obtain ⟨C,hC⟩ := ht.terms
  obtain ⟨hp,hm,hb⟩ := (program_at h).maximum
  refine ⟨_,_,40*C,hp,hm,?_⟩
  filter_upwards [hC] with n hn
  intro S hs
  refine (Nat.cast_le.mpr (hb n S hs)).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn S hs) (by positivity)

theorem selected_of_solves {a d : ℕ} (hd : 0 < d) (ha : 4*a ≤ d)
    (h : PaperSolves b c T q) (ht : PaperBudget (1/2+2*((a:ℝ)/d)) k T) :
    Selected b a d k q := by
  obtain ⟨K,R,D,hp,hD⟩ := rational_bound hd ha h ht
  obtain ⟨hc,hm,hb⟩ := hp.maximum
  refine ⟨K,R,D,⟨hc,hm⟩,?_⟩
  filter_upwards [hD] with n hn
  exact (Nat.cast_le.mpr (hb n)).trans hn

theorem linked_of_solves (h : PaperSolves b c T q) (ht : PaperBudget α k T) :
    Linked b α := by
  refine ⟨q,k,profile_of_solves h ht,?_⟩
  rintro a d hd ha rfl
  exact selected_of_solves hd ha h ht

theorem linked_of_main (hb : 2 ≤ b) (h : Implements b c T q) (ht : Budget α k T) :
    Linked b α := by
  obtain ⟨N,hN⟩ := (paper_steady hb h).complete
  exact linked_of_solves hN (guarded_total ht N).paper

end BSV2.RAM.Machine
