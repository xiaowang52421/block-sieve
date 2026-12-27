import BSV2.Size

/-! Bounds and available phases for padding a prime axis to a radix power. -/
namespace BSV2.Workspace
open Supply

def padK (l q : ℕ) := Nat.clog l (2*q)

def padSize (l q : ℕ) := l ^ padK l q

theorem padK_le {l q : ℕ} (hl : l=2 ∨ l=3) :
    padK l q ≤ 1+Nat.clog 2 q := by
  have hl' : 1<l := by omega
  apply (Nat.clog_le_iff_le_pow hl').mpr
  calc
    2*q ≤ 2 * 2^(Nat.clog 2 q) := Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 2^(1+Nat.clog 2 q) := by rw [pow_add]; simp
    _ ≤ l^(1+Nat.clog 2 q) := Nat.pow_le_pow_left (by omega) _

theorem padSize_bounds {l q : ℕ} (hl : l=2 ∨ l=3) (hq : 0<q) :
    2*q ≤ padSize l q ∧ padSize l q < 6*q := by
  have hl' : 1<l := by omega
  have hk : 0 < Nat.clog l (2*q) := Nat.clog_pos hl' (by omega)
  have h := Nat.mul_lt_mul_of_pos_right
    (Nat.pow_pred_clog_lt_self l (by omega : 1<2*q)) (by omega : 0<l)
  rw [← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hk] at h
  refine ⟨Nat.le_pow_clog hl' _, ?_⟩
  exact h.trans_le (by have := Nat.mul_le_mul_left (2*q) (show l≤3 by omega); omega)

theorem padCost_le {l q : ℕ} (hl : l=2 ∨ l=3) :
    1920*padK l q+489 ≤ 2409*(1+Nat.clog 2 q) := by
  have := padK_le (q:=q) hl
  omega

theorem padSize_dvd {p L q : ℕ} (hq : q≤L+1) :
    padSize (base p) q ∣ order p L := by
  apply dvd_mul_of_dvd_left
  exact Nat.pow_dvd_pow _ (Nat.clog_mono_right _ (by omega))

theorem padPhase {p d n L S q : ℕ} (D : Supply.Design p d n L S)
    (hq : q≤L+1) : Nonempty (Phase (AdjoinRoot D.poly) (padSize (base p) q)) := by
  apply D.roots
  · have hl : 0<base p := by unfold base; split <;> decide
    exact Nat.pow_pos hl
  · exact padSize_dvd hq

end BSV2.Workspace
