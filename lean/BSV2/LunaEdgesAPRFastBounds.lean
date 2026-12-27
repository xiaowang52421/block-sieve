import BSV2.LunaEdgesAPRFast
import BSV2.APRSharpEnd

/-! Cost and supply bounds for the fast sharp discovery program. -/
namespace BSV2.RAM
open Cost Filter Expr
variable {n : ℕ}

private theorem setup_overhead_le {h e L : ℕ} (hh : h+1 ≤ L) (he : e+1 ≤ L) :
    1000*(h+1)^2 + (8*h+13) + (8*e+3) + 5 + 4 + 200*(e+1) ≤ 2048*L^2 := by
  have hL : 1 ≤ L := by omega
  have hp := Nat.pow_le_pow_left hh 2
  have hl : L ≤ L^2 := by nlinarith
  nlinarith only [hh,he,hL,hp,hl]

theorem tight_search_bound (n : ℕ) :
    searchCost (sharpLimit n) ≤ 2^(49*Primes.span (ell n)) := by
  let u := Primes.span (ell n)
  have hu : 1 ≤ u := (ell_pos n).trans_le (Primes.span_lower _)
  have hd : 2 ≤ sharpLimit n := by
    unfold sharpLimit
    exact (show 2^1 ≤ 2^(14*u) from Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 65*(sharpLimit n)^3 := searchCost_cubic hd
    _ ≤ 2^7*(2^(14*u))^3 := Nat.mul_le_mul (by decide) le_rfl
    _ = 2^(7+42*u) := by
      rw [← pow_mul, ← pow_add]
      exact congrArg (fun x : ℕ => (2:ℕ)^x) (by omega : 7+(14*u)*3 = 7+42*u)
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem tight_setup_bound (n : ℕ) : tightSetupTime n ≤ 2^(50*Primes.span (ell n)) := by
  let u := Primes.span (ell n)
  have hu : 1 ≤ u := (ell_pos n).trans_le (Primes.span_lower _)
  have he : ell n ≤ u := Primes.span_lower _
  have hh : H n+1 ≤ 2^ell n := height_lt n
  have hel : ell n+1 ≤ 2^ell n := Nat.lt_two_pow_self
  have ho : 1000*(H n+1)^2 + (8*H n+13) + (8*ell n+3) + 5 + 4 +
      200*(ell n+1) ≤ 2^(13*u) := by
    calc
      _ ≤ 2048*(2^ell n)^2 := setup_overhead_le hh hel
      _ = 2^(11+2*ell n) := by
        rw [show (2048:ℕ)=2^11 by decide, ← pow_mul, ← pow_add]
        congr 1
        ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  change _ + searchCost (sharpLimit n) ≤ _
  calc
    _ ≤ 2^(13*u) + 2^(49*u) := Nat.add_le_add ho (tight_search_bound n)
    _ ≤ 2^(49*u) + 2^(49*u) := Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (by omega : 13*u ≤ 49*u)) _
    _ = 2^(49*u+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem tight_setup_time : ∀ᶠ n : ℕ in atTop, tightSetupTime n ≤ 2*n.sqrt := by
  filter_upwards [H_absorb_nat 18432 2, sharp_search_time] with n hn hs
  have hh := H_pos n
  have he : ell n+1 ≤ H n+2 := by have := ell_le_height n; omega
  have ho := setup_overhead_le (h:=H n) (e:=ell n) (L:=H n+2) (by omega) he
  have hp := Nat.pow_le_pow_left (show H n+2 ≤ 3*H n by omega) 2
  have ho' : 1000*(H n+1)^2 + (8*H n+13) + (8*ell n+3) + 5 + 4 +
      200*(ell n+1) ≤ 18432*(H n)^2 := ho.trans (by nlinarith only [hp])
  unfold tightSetupTime
  omega

theorem tight_parameter_eventually : ∀ᶠ n : ℕ in atTop, Smooth n (tightParameter n) :=
  tightParameter_smooth (by simpa only [sharpLimit] using Primes.sharp_supply)

theorem tight_parameter_sharp : ∀ᶠ n : ℕ in atTop,
    0 < tightParameter n ∧ n.sqrt^4 < Supply.allPrimes (tightParameter n) ∧
      tightParameter n+1 ≤ sharpLimit n := by
  filter_upwards [tightParameter_eq, Primes.sharp_supply] with n he hs
  rw [he]
  exact sharpParameter_ok hs

theorem tight_discovery_eventually : ∀ᶠ n : ℕ in atTop,
    Smooth n (tightParameter n) ∧ ∀ m s : Mem,
      Runs m (push s n) (2^wordBits n 3-1) (2*n.sqrt) (tightParameter n) tightFastDiscover := by
  filter_upwards [tight_parameter_eventually,tight_setup_time,
    eventually_ge_atTop (1:ℕ)] with n hs ht hn
  refine ⟨hs,fun m s => ?_⟩
  have hb := word_fits n (by decide : 0 < 3)
  exact (tight_fast_discover_ok m s hn (B:=2^wordBits n 3-1) (by omega)).mono ht

end BSV2.RAM

