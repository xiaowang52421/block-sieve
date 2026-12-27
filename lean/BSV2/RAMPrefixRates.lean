import BSV2.RAMRates
import BSV2.RAMFallback

/-! Concrete first-order programs for all preprocessing, with their own
time bounds. This theorem deliberately stops before the main convolution
and before correction contributions are accumulated. -/
namespace BSV2.RAM.Preparation
open Expr Cost Filter Asymptotics
variable {a : ℕ → ℕ} {e : Expr}

def prefixTime (a : ℕ → ℕ) (n : ℕ) := budget n (resolution a n) + 1
def startOnly (e : Expr) := startAll e .skip

def ProducesData (a : ℕ → ℕ) (e : Expr) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) ∧ Resolution n (resolution a n) ∧
    ∀ m s : Mem, ∃ w, Cmd.Runs m (push s n) (2^wordBits n 50-1)
      (prefixTime a n) w (startOnly e) ∧
      Keeps (scratch n) (Preparation.amount n) m w ∧ Ready w (scratch n) n (resolution a n)

theorem actual (h : Executes a e) : ProducesData a e := by
  filter_upwards [h] with n hn
  obtain ⟨hp,hs,he⟩ := hn
  refine ⟨hp,hs,fun m s => ?_⟩
  have hw := word_fits n (by decide : 0 < 50)
  obtain ⟨w,hk,hg,hc⟩ := he m s (2^wordBits n 50-1) (by omega) .skip
  exact ⟨w,hc w 1 (Trace.good_pay _ (Nat.zero_le _) _),hk,hg⟩

theorem time_budgeted (h : Denominator a e) : Budgeted a 1 (prefixTime a) := by
  apply Budgeted.window (h.mono fun _ he => he.1) 18401
  filter_upwards [executes h] with n hn
  have hs := hn.2.1
  have hw := width_ge (S:=resolution a n) (n:=n) (by have := hs.1; omega) hs.2.1
  have hpos := (show 0 < 32 by decide).trans_le (hs.1.trans (hs.2.1.trans hw))
  have h1 := Nat.mul_pos hpos (ell_pos n)
  unfold prefixTime budget
  rw [pow_one]
  nlinarith only [h1]

theorem classical_data :
    ProducesData (fun _ => 4) (lit 4) ∧
    (fun n => (prefixTime (fun _ => 4) n:ℝ)) =O[atTop]
      (fun n => target (1/4) n * (ell n:ℝ)) := by
  refine ⟨actual classical_prefix,?_⟩
  simpa only [pow_one] using (time_budgeted quarter_den).quarter

theorem adaptive_data {b : ℕ} {A : Appendix.Gen.Machines b} (D : Appendix.Gen.Suite A) :
    ProducesData (den D.registry.spent) (adaptive D) ∧
    ∀ ε : ℝ, 0 < ε → (fun n => (prefixTime (den D.registry.spent) n:ℝ)) =o[atTop] goalRate ε :=
  ⟨actual (adaptive_prefix D),fun _ he => (time_budgeted (adaptive_den D)).subpower
    (den_to_top _) he⟩

end BSV2.RAM.Preparation
