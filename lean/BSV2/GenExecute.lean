import BSV2.GenContext

/-! A single command emits the design in block 8, starting with the
machine configuration reached immediately after the correction. -/
namespace BSV2.RAM.Gen
open Supply Cost Filter Expr
open Recovery (context block gap)
variable {p : ℕ}

theorem scratch_small (d : ℕ) : ∀ᶠ n : ℕ in atTop, padding n^d ≤ n.sqrt := by
  filter_upwards [short_absorb d 8] with n hn
  simpa only [padding,← pow_mul,Nat.mul_comm (ell n^8) d] using hn

def designTime (n : ℕ) := n.sqrt+2

theorem design_budget (a : ℕ → ℕ) : Budgeted a 0 designTime := by
  refine ⟨3,?_⟩
  filter_upwards [sqrt_to_top.eventually (eventually_ge_atTop 1)] with n hn
  have ht : designTime n ≤ 3*n.sqrt := by unfold designTime; omega
  have hs : (1:ℝ) ≤ (H n:ℝ)^(1/(a n:ℝ)) :=
    Real.one_le_rpow (one_height n) (by positivity)
  have hx : (n.sqrt:ℝ) ≤ rateScale a n := le_mul_of_one_le_right (by positivity) hs
  rw [pow_zero,mul_one]
  apply (Nat.cast_le.mpr ht).trans
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

def GeneratedAt (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ) (S : ℕ) (h : Seed.Ready p n (parameter n) S)
    (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem), ∃ w,
      Cmd.Runs m (AtResolution.context s (a n) n S) B (designTime n) w c ∧
      Keeps (block n 8) (gap n) m w ∧ Plan h d (block n 8) w

theorem generates_at (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), GeneratedAt p d k c := by
  obtain ⟨c,k,H⟩ := (Case.setup p).uniform d
  refine ⟨.save (.reg 20) c,k,?_⟩
  filter_upwards [scratch_small k] with n hn
  intro a S h B hb m s
  have hx := (Nat.pow_le_pow_right (by omega : 0<n+2)
    (Nat.le_add_right 50 k)).trans hb
  have hy := (Nat.pow_le_pow_right (by omega : 0<n+2) (Nat.le_add_left k 50)).trans hb
  have hr := (Recovery.block_mono n (by decide : 8≤14)).trans (Recovery.blocks_fit hx)
  have R := slot_ok m 20 (s:=AtResolution.context s (a n) n S) rfl hr
  obtain ⟨w,W,hw,ht⟩ := H ⟨n,a,m,s,S,h⟩
  have h' := (Nat.sqrt_le_self n).trans ((Nat.le_succ n).trans (Recovery.gap_basic n).1)
  exact ⟨w,(Cmd.save_ok R ((W.expand hy).mono hn)).mono (by unfold designTime; omega),
    hw.subset le_rfl (Nat.add_le_add_left (hn.trans h') (block n 8)),ht⟩

def Generated (p d k : ℕ) [Fact p.Prime] (c : Cmd) :=
  ∀ᶠ n : ℕ in atTop, ∀ (a : ℕ → ℕ) (h : Seed.Ready p n (parameter n) (resolution a n))
    (B : ℕ), (n+2)^(50+k) ≤ B → ∀ (m s : Mem), ∃ w,
      Cmd.Runs m (context s a n) B (designTime n) w c ∧
      Keeps (block n 8) (gap n) m w ∧ Plan h d (block n 8) w

theorem generates (p d : ℕ) [Fact p.Prime] : ∃ (c : Cmd) (k : ℕ), Generated p d k c := by
  obtain ⟨c,k,h⟩ := generates_at p d
  refine ⟨c,k,?_⟩
  filter_upwards [h] with n hn
  exact fun a => hn a (resolution a n)

end BSV2.RAM.Gen
