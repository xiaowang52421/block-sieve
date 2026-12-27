import BSV2.LunaSelectAPRScan

/-! The guard is eventually true and the complete discovery expression uses
the sharper scan. -/
namespace BSV2.RAM
open Expr Cost Filter
variable {n B : ℕ}

theorem tight_guard_eventually : ∀ᶠ n : ℕ in atTop, ell n^3 < H n ∧ 113 ≤ ell n := by
  filter_upwards [ell_absorb_nat 2 3,ell_to_top.eventually (eventually_ge_atTop 113)]
    with n hn ht
  have hp := pow_pos (ell_pos n) 3
  exact ⟨by omega,ht⟩

theorem tightParameter_eq : ∀ᶠ n : ℕ in atTop, tightParameter n = sharpParameter n := by
  filter_upwards [tight_guard_eventually] with n h
  unfold tightParameter
  rw [ite_eq_left h]

theorem tightParameter_smooth
    (hs : ∀ᶠ n : ℕ in atTop, ∃ L : ℕ,
      0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n) :
    ∀ᶠ n : ℕ in atTop, Smooth n (tightParameter n) := by
  filter_upwards [tightParameter_eq,tight_guard_eventually,hs] with n he hg hs
  rw [he]
  obtain ⟨hp,ha,hu⟩ := sharpParameter_ok hs
  have hd : sharpLimit n ≤ limit n := by
    refine (sharpLimit_pow n).trans ?_
    unfold limit
    apply Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    have hh := Nat.mul_le_mul_right ((ell n)^2) (show 112 ≤ ell n by omega)
    nlinarith only [hh]
  exact ⟨hp,ha,hu.trans hd⟩

theorem tightParameter_log : ∀ n : ℕ,
    Real.log ((tightParameter n:ℝ)+1) ≤
      224*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) := by
  intro n
  unfold tightParameter
  split
  · exact sharpParameter_log_bound n
  · simp only [Nat.cast_zero,zero_add,Real.log_one]
    have hl : 0 ≤ Real.log ((ell n:ℝ)+1) := Real.log_nonneg (by
      have := ell_pos n
      exact_mod_cast (show 1 ≤ ell n+1 by omega))
    positivity

theorem tightParameter_rank_log {p n : ℕ} [Fact p.Prime]
    (h : ∃ L : ℕ, 0<L ∧ n.sqrt^4 < Supply.allPrimes L ∧ L+1 ≤ sharpLimit n)
    (hg : ell n^3 < H n ∧ 113 ≤ ell n) :
    Real.log (Seed.rank p (tightParameter n):ℝ) ≤
      453*(ell n:ℝ)*Real.log ((ell n:ℝ)+1) := by
  unfold tightParameter
  rw [ite_eq_left hg]
  exact sharpParameter_rank_log_bound h

def tightDiscover : Expr :=
  save computeRoot (save computeHeight (save computeEll (save computeCube tightScan)))

theorem tight_discover_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3 ≤ B) :
    Runs m (push s n) B (30*n.sqrt+66+searchCost (limit n))
      (tightParameter n) tightDiscover := by
  let u := push s n
  let v := push u n.sqrt
  let w := push v (H n)
  have a := root_ok m s (scale_small hB).1
  have b := height_ok m u hn hB
  have c := ell_ok m v hn hB
  have d := cube_ok m w hn hB
  have e := tight_scan_ok m u hn hB
  have h1 := height_le hn
  have h2 := ell_le_height n
  exact (save_ok a (save_ok b (save_ok c (save_ok d e)))).mono (by omega)

theorem tight_discover_fast_ok (m s : Mem) (hn : 0<n) (hB : (n+2)^3 ≤ B)
    (h : ell n^3 < H n ∧ 113 ≤ ell n) :
    Runs m (push s n) B
      (30*n.sqrt+66+200*(ell n+1)+searchCost (sharpLimit n))
      (tightParameter n) tightDiscover := by
  let u := push s n
  let v := push u n.sqrt
  let w := push v (H n)
  have a := root_ok m s (scale_small hB).1
  have b := height_ok m u hn hB
  have c := ell_ok m v hn hB
  have d := cube_ok m w hn hB
  have e := tight_scan_fast_ok m u hn hB h
  have h1 := height_le hn
  have h2 := ell_le_height n
  exact (save_ok a (save_ok b (save_ok c (save_ok d e)))).mono (by omega)

end BSV2.RAM

