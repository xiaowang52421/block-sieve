import BSV2.LunaEdgesInputSRecover
import BSV2.LunaRateInputS
import BSV2.RAMComplete

/-! Uniformity for an input resolution. The time, unlike the program and the fixed exponent, may depend on the two words received. -/
namespace BSV2.RAM.AtResolution
open Cost Filter
variable {α : ℝ} {b k d : ℕ} {T : ℕ → ℕ → ℕ}

def Budget (α : ℝ) (k : ℕ) (T : ℕ → ℕ → ℕ) :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Resolution n S →
    (T n S : ℝ) ≤ (C:ℝ) * inputAmount n S α * (ell n : ℝ)^k

def Implements (b d : ℕ) (T : ℕ → ℕ → ℕ) (p : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, Smooth n (parameter n) → Resolution n S →
    ∀ B, (n+2)^(50+d) ≤ B → ∀ z : Recovery.Space n b S B,
      ∀ (F G : ℕ → ZMod b) (m s : Mem), Inputs n F G m → Recovery.Finished m z.labels F G →
      ∃ u, Cmd.Runs m (context s 0 n S) B (T n S) u p ∧ Recovery.Columns u z.labels F G

def Solves (b c : ℕ) (T : ℕ → ℕ → ℕ) (p : Cmd) :=
  0 < c ∧ ∀ n S : ℕ, Resolution n S → ∀ (f g : ℕ → ZMod b) (m s : Mem),
    Inputs n (pref f) (pref g) m →
    ∃ w, Cmd.Runs m (frame s [n,S]) (2^wordBits n c-1) (T n S) w p ∧
      Holds n 2 (pref (dirMul f g)) w

end BSV2.RAM.AtResolution
