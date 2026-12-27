import BSV2.MachineBalanced
import BSV2.LunaReachMeterRates

/-! The supplied and selected resolution bounds on one convolution body, measured in finite-word primitives. -/
namespace BSV2.RAM.Machine
open BitCost FiniteWords
variable {bits R K b n a t : ℕ} {P : List Instr} {xs : List ℕ}

open Cost Filter AtResolution Lower
variable {α : ℝ} {q : Cmd} {d k : ℕ}

/-- A supplied resolution is a second input word. Time is the greatest actual
cost over all initial register and memory arrays representing valid inputs. -/
def MeasuredProfile (b : ℕ) (α : ℝ) (k : ℕ) (q : Cmd) :=
  ∃ K R C : ℕ, Size K R (compile q) ∧
    (∀ n S, PaperRange n S → AnswerCost b K R (compile q) n [n,S]) ∧
    ∀ᶠ n : ℕ in atTop, ∀ S, PaperRange n S →
      (work b K R (compile q) n [n,S]:ℝ) ≤ (C:ℝ)*((n.sqrt:ℝ) +
        ((S:ℝ)*(H n:ℝ)^(α-1/2)+(n:ℝ)/S)*(ell n:ℝ)^k)

/-- The only external parameter word is now the size. The numerator and
denominator are constants of the selection program. -/
def MeasuredSelection (b a d k : ℕ) (q : Cmd) :=
  let P := compile (Rational.program a d q)
  ∃ K R C : ℕ, RunsProblem b K R P ∧ ∀ᶠ n : ℕ in atTop,
    (totalWork b K R P n:ℝ) ≤ (C:ℝ)*(n.sqrt:ℝ)*(H n:ℝ)^((a:ℝ)/d)*(ell n:ℝ)^k

def MeasuredTradeoff (b : ℕ) (α : ℝ) :=
  ∃ (q : Cmd) (k : ℕ), MeasuredProfile b α k q ∧
    ∀ a d : ℕ, 0 < d → 4*a ≤ d → α = 1/2+2*((a:ℝ)/d) → MeasuredSelection b a d k q

theorem ResolutionProfile.measured (h : ResolutionProfile b α k q) (hb : 2 ≤ b) :
    MeasuredProfile b α k q := by
  obtain ⟨K,R,C,_,rfl,hs,hc,ht⟩ := MeterRate.ResolutionProfile.meter h hb
  exact ⟨K,R,C,hs,fun n S hr => (hc n S hr).1,ht⟩

theorem Selected.measured (h : Selected b a d k q) (hb : 2 ≤ b) :
    MeasuredSelection b a d k q := by
  obtain ⟨K,R,C,hp,ht⟩ := h
  have hr := hp.runs hb
  refine ⟨K,R,4*C,hr,?_⟩
  filter_upwards [ht] with n hn
  let P := compile (Rational.program a d q)
  have hc : (totalWork b K R P n:ℝ) ≤ 4 * (worst b K R P n:ℝ) := by
    exact_mod_cast (hr.2 n).2.2
  refine hc.trans ((mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 4 by norm_num)).trans_eq ?_)
  push_cast
  ring

theorem Linked.measured (h : Linked b α) (hb : 2 ≤ b) : MeasuredTradeoff b α := by
  obtain ⟨q,k,hp,hs⟩ := h
  exact ⟨q,k,hp.measured hb,fun a d hd ha he => (hs a d hd ha he).measured hb⟩

theorem MeasuredTradeoff.rational {u : ℚ} (h : MeasuredTradeoff b (u:ℝ))
    (hl : (1:ℝ)/2 ≤ (u:ℝ)) (hh : (u:ℝ) ≤ 1) :
    ∃ (q : Cmd) (k a d : ℕ), MeasuredProfile b (u:ℝ) k q ∧ 0 < d ∧
      4*a ≤ d ∧ ((u:ℝ)-1/2)/2 = (a:ℝ)/d ∧ MeasuredSelection b a d k q := by
  obtain ⟨q,k,hp,hs⟩ := h
  obtain ⟨a,d,hd,ha,he⟩ := rational_exponent u hl hh
  exact ⟨q,k,a,d,hp,hd,ha,he,hs a d hd ha (by linarith)⟩

end BSV2.RAM.Machine
