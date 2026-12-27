import BSV2.RAMPrepared

/-! The entire preprocessing prefix starts with a single register n.
All other data are read from the compact table layout or computed.
The continuation is evaluated in the *resulting* memory. -/
namespace BSV2.RAM.Preparation
open Expr Lookup Factors Sieve Cost Filter
variable {a : ℕ → ℕ} {e : Expr} {n S : ℕ}

def startAll (e : Expr) (c : Cmd) := prefixCode e (openArrays (.seq segments c))
def saved (s : Mem) (a : ℕ → ℕ) (n : ℕ) :=
  let u := push (push (push (push s n) (parameter n)) n) (a n)
  push (start u (scratch n) n (a n)) n.sqrt
def doneRegs (s : Mem) (a : ℕ → ℕ) (n : ℕ) :=
  fullRegs (saved s a n) (scratch n) n (resolution a n)
def totalCost (n S : ℕ) := costInit n+dataCost n S
def budget (n S : ℕ) := 18400*width n S*ell n

theorem budget_ok (hs : Resolution n S) : totalCost n S ≤ budget n S := by
  have he := hs.1
  have hm := hs.2.1
  have h := width_ge (by omega : 0 < S) hm
  have ht := ell_pos n
  have hl := Nat.mul_le_mul_right (ell n) h
  have hr := Nat.mul_le_mul_right (ell n) (show 32 ≤ n.sqrt by omega)
  unfold totalCost costInit dataCost budget
  nlinarith only [ht,hl,hr]

def Executes (a : ℕ → ℕ) (e : Expr) :=
  ∀ᶠ n in atTop, Smooth n (parameter n) ∧ Resolution n (resolution a n) ∧
    ∀ (m s : Mem) (B : ℕ), (n+2)^50 ≤ B → ∀ c : Cmd,
      ∃ v, Keeps (scratch n) (Preparation.amount n) m v ∧
        Ready v (scratch n) n (resolution a n) ∧
        ∀ w t, Cmd.Runs v (doneRegs s a n) B t w c →
          Cmd.Runs m (push s n) B (budget n (resolution a n)+t) w (startAll e c)

theorem executes (h : Denominator a e) : Executes a e := by
  filter_upwards [initialize_ok h,H_to_top.eventually (eventually_ge_atTop 2048)] with n hn hh
  obtain ⟨hp,hr,hinit⟩ := hn
  refine ⟨hp,hr,fun m s B hw c => ?_⟩
  obtain ⟨u,hk,hg,hpre⟩ := hinit m s B hw
  have hS := hr.1
  obtain ⟨v,hf,hg',hpost⟩ := arrays_ok (saved s a n) hg hh (by omega) hr.2.1
    (scratch_room hw).2.1 (finish_room hw) c
  refine ⟨v,hk.adjacent hf,hg',fun w t hc => ?_⟩
  have hb := budget_ok hr
  unfold totalCost at hb
  exact (hpre _ _ _ (hpost w t hc)).mono (by omega)

theorem classical_prefix : Executes (fun _ => 4) (lit 4) := executes quarter_den

theorem adaptive_prefix {b : ℕ} {A : Appendix.Gen.Machines b} (D : Appendix.Gen.Suite A) :
    Executes (den D.registry.spent) (adaptive D) := executes (adaptive_den D)

end BSV2.RAM.Preparation
