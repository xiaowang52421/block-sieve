import BSV2.LunaSectionSlowVerifier

/-! Pad the certificate audit, not the mathematical certificate. -/
namespace BSV2.Appendix.Gen
open Cost Filter
variable {b : ℕ} {A : Machines b}

def Suite.slow (D : Suite A) : Suite A :=
  { D with test := fun q => (D.test q).slow }

theorem Suite.spent_slow (D : Suite A) (q : Part b) (j : ℕ) :
    3^j ≤ D.slow.registry.spent j := by
  have h := (D.test q).slow_audit j
  exact h.trans ((le_max_right _ _).trans (D.slow.registry.need_le q j))

theorem Suite.stage_pow_le (D : Suite A) (q : Part b) :
    ∀ᶠ n : ℕ in atTop, 2^(stage D.slow.registry.spent n) ≤ ell n := by
  filter_upwards [completed D.slow.registry.spent] with n hn
  exact ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
    (D.spent_slow q _)).trans hn.2.2

theorem Suite.stage_le_log (D : Suite A) (q : Part b) :
    ∀ᶠ n : ℕ in atTop, stage D.slow.registry.spent n ≤ Nat.log 2 (ell n) := by
  filter_upwards [D.stage_pow_le q] with n hn
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ell_pos n).ne').mpr hn

end BSV2.Appendix.Gen
