import BSV2.LunaSelectAPRScanRate
import BSV2.APR
import BSV2.APRSharpEnd

/-! Uniform discovery uses the short APR cutoff, even though the scan
retains its last successful candidate. The more generous bounds below
are convenient for composing the subsequent program stages. -/
namespace BSV2.RAM
open Expr Cost Filter
variable {n B : ℕ}

def scanCore : Expr := tightScan

def parameter (n : ℕ) := tightParameter n

theorem scan_core_ok (m s : Mem) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (discoveryFrame s n) B (18+searchCost (limit n)) (parameter n) scanCore :=
  tight_scan_ok m s hn hB

def discover : Expr := tightDiscover

theorem discover_ok (m s : Mem) (hn : 0 < n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s n) B (30*n.sqrt+66+searchCost (limit n)) (parameter n) discover :=
  tight_discover_ok m s hn hB

theorem parameter_sound (n : ℕ) : parameter n = 0 ∨ Smooth n (parameter n) := by
  unfold parameter tightParameter
  split
  next hg =>
    have hd : sharpLimit n ≤ limit n := by
      refine (sharpLimit_pow n).trans ?_
      unfold limit
      apply Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      have hh := Nat.mul_le_mul_right ((ell n)^2) (show 112 ≤ ell n by omega)
      nlinarith only [hh]
    rcases chosen_spec (threshold n) (sharpLimit n) with h|h
    · exact Or.inl h.1
    · exact Or.inr ⟨h.1,h.2.2,le_trans (show sharpParameter n+1 ≤ sharpLimit n from h.2.1) hd⟩
  next => exact Or.inl rfl

theorem parameter_eventually : ∀ᶠ n in atTop, Smooth n (parameter n) :=
  tightParameter_smooth (by simpa only [sharpLimit] using Primes.sharp_supply)

theorem uniform_discovery :
    ∀ᶠ n in atTop, Smooth n (parameter n) ∧
      ∀ m s : Mem, Runs m (push s n) (2^wordBits n 3-1) (32*n.sqrt) (parameter n) discover := by
  filter_upwards [parameter_eventually,search_time,sqrt_to_top.eventually (eventually_ge_atTop 66),
    eventually_ge_atTop (1:ℕ)] with n h h' hm hn
  have hb := word_fits n (by decide : 0 < 3)
  exact ⟨h,fun m s => (discover_ok m s hn (B:=2^wordBits n 3-1) (by omega)).mono (by omega)⟩

end BSV2.RAM
