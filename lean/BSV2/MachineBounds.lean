import BSV2.MachineMain
import BSV2.RAMGeneratedKernels
import BSV2.LunaMovesRationalBound

/-! The transfer and balancing bounds under ordinary generated shears, and a fixed flat implementation of the rational selector. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open Asymptotics Cost Filter
variable {b : ℕ} {α : ℝ}
open Main AtResolution

def AtRate (b : ℕ) (α : ℝ) :=
  ∃ (K R k : ℕ) (P : List Instr) (T : ℕ → ℕ), Program b K R P T ∧
    (fun n => (T n:ℝ)) =O[atTop] (fun n => Cost.target α n*(ell n:ℝ)^k)

theorem at_rate [NeZero b] {c : ℕ} {T : ℕ → ℕ} {q : Cmd}
    (h : TablesWithin b c T q) (ht : (fun n => (T n:ℝ)) =O[atTop]
      (fun n => Cost.target α n*(ell n:ℝ)^k)) : AtRate b α := by
  refine ⟨_,_,k,_,_,program h,?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using ht.const_mul_left 40

theorem transfer_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : AtRate b (α-1/2) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨_,_,_,_,h,ht⟩ := generated_transfer hb hu hl hh
  exact at_rate h ht

theorem balance_bound (hb : 2 ≤ b) (hu : GeneratedKernels b α)
    (hl : 1/2 ≤ α) (hh : α ≤ 1) : AtRate b ((α-1/2)/2) := by
  let : NeZero b := ⟨by omega⟩
  obtain ⟨_,_,_,_,h,ht⟩ := generated_balanced hb hu hl hh
  exact at_rate h ht

def Curve (b : ℕ) (α : ℝ) :=
  ∃ (K R k C : ℕ) (P : List Instr) (T : ℕ → ℕ → ℕ), ProgramAt b K R P T ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

theorem of_paper_solves [NeZero b] {T : ℕ → ℕ → ℕ} {c : ℕ} {q : Cmd}
    (h : PaperSolves b c T q) (ht : PaperBudget α k T) : Curve b α := by
  obtain ⟨C,hC⟩ := ht.terms
  refine ⟨_,_,k,40*C,_,_,program_at h,?_⟩
  filter_upwards [hC] with n hn
  intro S hs
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn S hs) (by positivity)

theorem rational_bound [NeZero b] {a d c : ℕ} {T : ℕ → ℕ → ℕ} {q : Cmd}
    (hd : 0<d) (ha : 4*a≤d) (h : PaperSolves b c T q)
    (ht : PaperBudget (1/2+2*((a:ℝ)/d)) k T) :
    ∃ (K R D : ℕ), Program b K R (compile (Rational.program a d q))
      (fun n => 40*Rational.time a d T n) ∧
      ∀ᶠ n : ℕ in atTop, ((40*Rational.time a d T n:ℕ):ℝ) ≤
        (D:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k := by
  obtain ⟨D,hq,hT⟩ := Rational.balanced_bound hd ha h ht
  refine ⟨_,_,40*D,program hq,?_⟩
  filter_upwards [hT] with n hn
  simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using
    mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 40)

end BSV2.RAM.Machine
