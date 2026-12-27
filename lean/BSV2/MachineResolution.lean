import BSV2.MachineTables
import BSV2.ResolutionAssemble

/-! Compile the paper's two-parameter algorithm to the same finite machine, with a uniform multiplier on time. The input resolution is held in register one. -/
namespace BSV2.RAM.Machine
open Lower
variable {M t i j k : ℕ} {P : List Instr} {s u v : Cfg}

open FiniteWords
variable {b K c n S R : ℕ} {q : Cmd} {xs : List ℕ}
open AtResolution Cost Filter

def SolvesAt (b K R : ℕ) (P : List Instr) (T : ℕ → ℕ → ℕ) :=
  slots P ≤ R ∧
  (∀ n, Nat.log 2 (n+2) ≤ wordBits n K ∧ wordBits n K ≤ 2*K*Nat.log 2 (n+2)) ∧
  ∀ n S, PaperRange n S → Handles b K R P n [n,S] (T n S)

theorem Compiles.resolution [NeZero b] {T : ℕ → ℕ → ℕ} (h : Compiles q P)
    (hh : PaperSolves b c T q) :
    SolvesAt b (c+b+8) (slots P+2) P (fun n S => 40*T n S) := by
  have hc : c ≤ c+b+8 := by omega
  have hp : 0 < c+b+8 := by omega
  refine ⟨Nat.le_add_right ..,fun n => word_bits_bounds n hp,fun n S hs => ?_⟩
  have hS : S ≤ n := hs.2.trans (Nat.sqrt_le_self _)
  apply h.handles (by omega) (by omega) (Nat.le_add_right ..) (by simp)
    (by simpa using hS)
  intro F G m s hi
  have hf := tableDelta_onTable (n:=n) F
  have hg := tableDelta_onTable (n:=n) G
  have hm : Inputs n (pref (tableDelta F)) (pref (tableDelta G)) m :=
    ⟨fun x hx => (hi.1 x hx).trans (congrArg ZMod.val (hf x hx)),
      fun x hx => (hi.2 x hx).trans (congrArg ZMod.val (hg x hx))⟩
  obtain ⟨w,hw,ho⟩ := hh.2 n S hs (tableDelta F) (tableDelta G) m s hm
  have hb : 2^wordBits n c-1 ≤ wordSize n (c+b+8)-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) (wordBits_mono n hc)) _
  refine ⟨w,hw.expand hb,fun x hx => ?_⟩
  exact (ho x hx).trans (congrArg ZMod.val (tableConvolution_eq hf hg hx).symm)

def ResolutionBound (b : ℕ) (α : ℝ) :=
  ∃ (K R k C : ℕ) (P : List Instr) (T : ℕ → ℕ → ℕ), SolvesAt b K R P T ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (T n S : ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

theorem Compiles.resolution_bound [NeZero b] {T : ℕ → ℕ → ℕ} {α : ℝ}
    (h : Compiles q P) (hh : PaperSolves b c T q) (ht : PaperBudget α k T) :
    ResolutionBound b α := by
  obtain ⟨C,hC⟩ := ht.terms
  refine ⟨_,_,k,40*C,P,_,h.resolution hh,?_⟩
  filter_upwards [hC] with n hn
  intro S hs
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hn S hs) (by positivity)

end BSV2.RAM.Machine
