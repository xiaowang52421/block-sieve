import BSV2.BoundaryTotal

/-!
Public Section 6 interface. All sufficiently large inputs satisfy the
three finite guards. We give an explicit cutoff and an asymptotic statement
for every width function eventually dominating the integer square root.
-/
namespace BSV2.Boundary
open Filter Asymptotics
variable {n m W H ell b C D lam : ℕ}

/-- Replace the two recurrence allowances by individual generator and
replay counts, without changing any of the other charges. -/
def charged (n m W H ell b : ℕ) (f g : ℕ → ℕ) :=
  (m + sieveLoops n m W H + scans n m W + classify n m W H ell +
    tableFillWork b H ell + generation ell g) +
  repeatBands (directLoops n m W H ell + 4*packetWork n m W H ell +
    transposeWork n m W H ell b + replays n m W H ell b f)

theorem charged_le_total (n m W H ell b C D : ℕ) (hl : lam=2 ∨ lam=3)
    (f g : ℕ → ℕ)
    (hf0 : ∀ u, ShortCost.bits u ≤ 32 → f u ≤ C*u^2)
    (hf1 : ∀ u, 32 < ShortCost.bits u →
      f u ≤ ShortCost.radix lam u * f (ShortCost.degree lam u) + C*u*ShortCost.bits u)
    (hg0 : ∀ u, ShortCost.bits u ≤ 32 → g u ≤ C*(u+1)^D)
    (hg1 : ∀ u, 32 < ShortCost.bits u →
      g u ≤ ShortCost.radix lam u * g (ShortCost.degree lam u) + C*(u+1)^D) :
    charged n m W H ell b f g ≤ total n m W H ell b lam C D hl := by
  rw [charged,total,repeatBands_eq,repeatBands_eq]
  exact Nat.add_le_add
    (Nat.add_le_add_left (generation_le_gateBuild _ _ _ hl _ hg0 hg1) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (replays_le_gateWork _ _ _ _ _ _ _ hl _ hf0 hf1) _))

def threshold (b D : ℕ) := 64 + 300000*(slotBits b+6) + (D+4)

theorem guards_of_large_ell (h : threshold b D ≤ ell) :
    64 ≤ ell ∧ 300000*(slotBits b+6) ≤ ell^4 ∧ D+4 ≤ ell := by
  unfold threshold at h
  have he : ell ≤ ell^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < ell) (by decide : 1 ≤ 4)
  omega

theorem large_ell (hH : H = Nat.log 2 m+1) (hell : ell = Nat.clog 2 H+1)
    {e : ℕ} (hm : 2^(2^e) ≤ m) : e ≤ ell := by
  have hpos : m ≠ 0 := ((by positivity : 0 < (2:ℕ)^(2^e)).trans_le hm).ne'
  have hl := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hpos).mpr hm
  have hc := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2^e < H by omega)
  omega

def height (n : ℕ) := Nat.log 2 n.sqrt + 1

def depth (n : ℕ) := Nat.clog 2 (height n) + 1

def cutoff (b D : ℕ) := (2^(2^threshold b D))^2

theorem depth_ge (hn : cutoff b D ≤ n) : threshold b D ≤ depth n := by
  unfold cutoff at hn
  rw [sq] at hn
  exact large_ell (m:=n.sqrt) (H:=height n) rfl rfl (Nat.le_sqrt.mpr hn)

theorem total_of_large_n (C : ℕ) (hb : 2 ≤ b) (hl : lam=2 ∨ lam=3)
    (hn : cutoff b D ≤ n) (hw : n.sqrt ≤ W) :
    total n n.sqrt W (height n) (depth n) b lam C D hl ≤ factor b C*W*(depth n)^34 := by
  obtain ⟨he,hp,hd⟩ := guards_of_large_ell (depth_ge hn)
  exact total_le rfl rfl rfl he hw hb hp hd hl C

theorem total_isBigO (C D : ℕ) (hb : 2 ≤ b) (hl : lam=2 ∨ lam=3)
    (width : ℕ → ℕ) (hw : ∀ᶠ n in atTop, n.sqrt ≤ width n) :
    (fun n : ℕ => (total n n.sqrt (width n) (height n) (depth n) b lam C D hl : ℝ))
      =O[atTop] (fun n : ℕ => ((width n * (depth n)^34 : ℕ) : ℝ)) := by
  refine isBigO_iff.mpr ⟨factor b C,?_⟩
  filter_upwards [hw,eventually_ge_atTop (cutoff b D)] with n hwidth hn
  rw [Real.norm_natCast,Real.norm_natCast,← Nat.cast_mul,← mul_assoc]
  exact Nat.cast_le.mpr (total_of_large_n C hb hl hn hwidth)

end BSV2.Boundary
