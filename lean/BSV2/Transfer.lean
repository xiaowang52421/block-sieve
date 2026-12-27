import BSV2.Accounts

/-!
The cost transfer is a universal implication, not an existence assertion for RAM programs.
One log-uniform estimate covers all coefficient rings and all resolutions.
-/
namespace BSV2.Cost
open Finset Supply Real Filter Asymptotics
variable {b n S k K a d : ℕ} {α β ε : ℝ}

theorem parts_le (b : ℕ) : Fintype.card (Part b) ≤ b := by
  rw [Fintype.card_coe]
  apply le_trans _ (Nat.card_divisors_le_self b)
  apply card_le_card
  intro p hp
  exact Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hp).2

/-- Dimensions and disjoint counters. This structure does not identify a word-RAM run. -/
structure Ledger (b n S : ℕ) where
  L : ℕ
  primeSizes : Smooth n L
  resolution : Resolution n S
  plan : DesignFamily b n L S
  crtAndSetup : ℕ
  times : Part b → Counts

namespace Ledger
variable (M : Ledger b n S)

def total := M.crtAndSetup + ∑ p : Part b, (M.times p).total n

noncomputable def result (F G : ℕ → ZMod b) :=
  parallel M.plan (Grid.labels n S M.resolution.1 M.resolution.2.1) F G

structure Within (α : ℝ) (k K : ℕ) : Prop where
  base : M.crtAndSetup ≤ load n k * n.sqrt
  components : ∀ p, Fits (M.plan p) α k K (M.times p)

theorem result_exact [NeZero b] {F G f g : ℕ → ZMod b}
    (hf : OnTable n F (pref f)) (hg : OnTable n G (pref g)) :
    OnTable n (M.result F G) (pref (dirMul f g)) :=
  parallel_exact _ _ hf hg

theorem joined (h : M.Within α k K) (ha : (1:ℝ)/2 ≤ α)
    (hReady : ∀ (p d L S : ℕ) (D : Design p d n L S), Smooth n L →
      D.layout.N * perAddress D ^ K ≤ S ∧ shortSize D ^ K ≤ n.sqrt) :
    (M.total:ℝ) ≤ ((b:ℝ)+1)*factor n k*amount n S α := by
  have hleft : M.crtAndSetup ≤ factor n k * n.sqrt := by
    have hl := small_load n k
    exact h.base.trans (Nat.mul_le_mul_right _ (by omega))
  have hc : (M.crtAndSetup:ℝ) ≤ factor n k * (n.sqrt:ℝ) := by exact_mod_cast hleft
  have hbase : (M.crtAndSetup:ℝ) ≤ factor n k * amount n S α := by
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold amount
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hy (p : Part b) : ((M.times p).total n:ℝ) ≤ factor n k * amount n S α :=
    variable_finite ha M.resolution M.primeSizes (h.components p)
      (hReady _ _ _ _ (M.plan p) M.primeSizes)
  have hu := sum_le_card_nsmul univ (fun p => ((M.times p).total n:ℝ))
    ((factor n k:ℝ)*amount n S α) (fun p _ => hy p)
  rw [card_univ,nsmul_eq_mul] at hu
  have ht : (Fintype.card (Part b):ℝ) ≤ b := by exact_mod_cast parts_le b
  have htail := hu.trans (mul_le_mul_of_nonneg_right ht
    (mul_nonneg (by positivity) (amount_nonneg ..)))
  unfold total
  rw [Nat.cast_add,Nat.cast_sum]
  linarith

end Ledger

theorem balanced_all (b k K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a d : ℕ) (M : Ledger b n (balanced n a d)),
      0 < d → a ≤ d → M.Within (1/2+2*((a:ℝ)/d)) k K →
        (M.total:ℝ) ≤ (45*((b:ℝ)+1))*factor n k*n.sqrt*(H n:ℝ)^((a:ℝ)/d) := by
  filter_upwards [generation_ready K] with n hn
  intro a d M hd ha hf
  have he := amount_bound hd ha M.resolution rfl
  have hg := M.joined hf (le_add_of_nonneg_right (by positivity)) hn
  apply hg.trans
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

theorem transfer_equal (b k K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (α : ℝ) (M : Ledger b n n.sqrt),
      (1:ℝ)/2 ≤ α → M.Within α k K →
        (M.total:ℝ) ≤ (38*((b:ℝ)+1))*factor n k*n.sqrt*(H n:ℝ)^(α-1/2) := by
  filter_upwards [generation_ready K] with n hn
  intro α M ha hf
  have he := amount_equal_width M.resolution.1 ha
  apply (M.joined hf ha hn).trans
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
  exact le_of_eq (by ring)

noncomputable def target (ε : ℝ) (n : ℕ) := (n.sqrt:ℝ)*(H n:ℝ)^ε

noncomputable def classical (k n : ℕ) := target (1/4) n * (ell n:ℝ)^(k+9)

/-- The certificate must bound the measured time, uniformly over all supplied table entries. -/
def Audited (b k K : ℕ) (a d time : ℕ → ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, 0 < d n ∧ a n ≤ d n ∧
    ∃ M : Ledger b n (balanced n (a n) (d n)),
      M.Within (1/2+2*((a n:ℝ)/d n)) k K ∧ time n ≤ M.total

theorem audit_bound {a d t : ℕ → ℕ} (h : Audited b k K a d t) :
    ∀ᶠ n : ℕ in atTop,
    (t n:ℝ) ≤ (45*((b:ℝ)+1))*factor n k*n.sqrt*(H n:ℝ)^((a n:ℝ)/d n) := by
  filter_upwards [h,balanced_all b k K] with n hn ht
  obtain ⟨hd,ha,M,hm,hl⟩ := hn
  exact (Nat.cast_le.mpr hl).trans (ht _ _ M hd ha hm)

theorem classical_bound {t : ℕ → ℕ}
    (h : Audited b k K (fun _ => 1) (fun _ => 4) t) :
    (fun n => (t n:ℝ)) =O[atTop] classical k := by
  apply IsBigO.of_bound (45*((b:ℝ)+1)*1600*(k+1))
  filter_upwards [audit_bound h] with n hn
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ t n),
    Real.norm_of_nonneg (show 0 ≤ classical k n by unfold classical target; positivity)]
  rw [factor_eq] at hn
  apply hn.trans
  unfold classical target
  push_cast
  exact le_of_eq (by ring)

theorem epsilon_bound {a d t : ℕ → ℕ} (h : Audited b k K a d t)
    {δ : ℝ} (hd : δ < ε) (ha : ∀ᶠ n in atTop, (a n:ℝ)/d n ≤ δ) :
    (fun n => (t n:ℝ)) =O[atTop] target ε := by
  apply IsBigO.of_bound (45*((b:ℝ)+1))
  filter_upwards [audit_bound h,ha,ell_absorb (sub_pos.mpr hd) (1600*((k:ℝ)+1)) (k+9)]
    with n hn hδ he
  have hh := H_pos n
  rw [Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ t n),
    Real.norm_of_nonneg (show 0 ≤ target ε n by unfold target; positivity)]
  apply hn.trans
  have hf : (factor n k:ℝ) ≤ (H n:ℝ)^(ε-δ) := by
    rw [factor_eq]
    push_cast
    exact he
  have hr := Real.rpow_le_rpow_of_exponent_le (one_height n) hδ
  calc
    _ ≤ 45*((b:ℝ)+1)*(H n:ℝ)^(ε-δ)*n.sqrt*(H n:ℝ)^δ := by gcongr
    _ = _ := by
      unfold target
      rw [Real.rpow_sub (by positivity)]
      field_simp

end BSV2.Cost

