import BSV2.Balance

/-!
A finite transfer lemma for *word counts*. Local bounds are hypotheses here and
are kept separate from numerical correctness. This is not an execution axiom.
-/
namespace BSV2.Cost
open Finset Filter Real Supply

structure Counts where
  /-- Input scan and output. -/
  scan : ℕ
  /-- Shared computation on short data. -/
  build : ℕ
  /-- Work repeated once for each long-transform address. -/
  generate : ℕ
  /-- Word operations in the three packed transforms and their reversals, by layer. -/
  transform : ℕ → ℕ
  /-- Changes of packing direction. -/
  swap : ℕ
  /-- Products and linear forms at the frequencies. -/
  localOps : ℕ
  /-- Window, sieving, and the three exterior regions. -/
  outside : ℕ

def Counts.total (T : Counts) (n : ℕ) :=
  T.scan + T.build + T.generate + (∑ j ∈ loop (H n), T.transform j) +
    T.swap + T.localOps + T.outside

variable {p b d L S n k K : ℕ} {α β : ℝ} {D : Design p d n L S} {T : Counts}

def load (n k : ℕ) := (k+1) * ell n^k

/-- The two generation terms are allowed very large per-gate polynomial overheads.
k controls the polylogarithmic overheads, K the one-time construction. -/
structure Fits (D : Design p d n L S) (α : ℝ) (k K : ℕ) (T : Counts) : Prop where
  scan : T.scan ≤ load n k * n.sqrt
  build : T.build ≤ shortSize D ^ K
  generate : T.generate ≤ D.layout.N * perAddress D ^ K
  transform : ∀ j ∈ loop (H n), (T.transform j:ℝ)*H n ≤
    (load n k:ℝ)*D.layout.e*D.layout.r*D.layout.N*profile (H n) α (deficit D.layout.N j)
  swap : T.swap ≤ load n k * S
  localOps : T.localOps ≤ load n k * S
  outside : T.outside ≤ load n k * width n S

def factor (n k : ℕ) := 1600 * load n k * ell n ^ 9

theorem load_pos (n k : ℕ) : 0 < load n k :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (ell_pos n))

theorem factor_pos (n k : ℕ) : 0 < factor n k :=
  Nat.mul_pos (Nat.mul_pos (by decide) (load_pos n k)) (Nat.pow_pos (ell_pos n))

theorem factor_eq (n k : ℕ) : factor n k = 1600*(k+1)*ell n^(k+9) := by
  unfold factor load
  rw [pow_add]
  ring

theorem finite_transform (ha : (1:ℝ)/2 ≤ α) (hs : Resolution n S) (hl : Smooth n L)
    (h : Fits D α k K T) :
    ((∑ j ∈ loop (H n), T.transform j : ℕ):ℝ) ≤ factor n k * S * (H n:ℝ)^(α-1/2) := by
  have hg : (layerGap (H n) D.layout.N:ℝ) ≤ 16*(ell n:ℝ)^8 := by
    exact_mod_cast gap_le D hs hl
  have he : (1:ℝ) ≤ ell n := by exact_mod_cast ell_pos n
  have hu := layers_to_words ha (Nat.cast_nonneg (α:=ℝ) (load n k))
    D.lengthHi T.transform h.transform
  apply hu.trans
  calc
    _ ≤ 33*(load n k:ℝ)*S*(H n:ℝ)^(α-1/2) * (16*(ell n:ℝ)^8) * (3*ell n) := by
      gcongr
      linarith
    _ = 1584 * (load n k:ℝ) * (ell n:ℝ)^9 * S * (H n:ℝ)^(α-1/2) := by ring
    _ ≤ _ := by unfold factor; push_cast; gcongr; norm_num

theorem small_load (n k : ℕ) : 5*load n k ≤ factor n k := by
  have hp := Nat.pow_pos (n:=9) (ell_pos n)
  unfold factor
  exact (Nat.mul_le_mul_right _ (show 5 ≤ 1600 by decide)).trans (Nat.le_mul_of_pos_right _ hp)

noncomputable def amount (n S : ℕ) (α : ℝ) :=
  (n.sqrt:ℝ) + (S:ℝ)*(H n:ℝ)^(α-1/2) + width n S

theorem amount_nonneg (n S : ℕ) (α : ℝ) : 0 ≤ amount n S α := by unfold amount; positivity

theorem variable_finite (ha : (1:ℝ)/2 ≤ α) (hs : Resolution n S) (hl : Smooth n L)
    (h : Fits D α k K T)
    (hg : D.layout.N * perAddress D ^ K ≤ S ∧ shortSize D ^ K ≤ n.sqrt) :
    (T.total n:ℝ) ≤ factor n k * amount n S α := by
  have hlocal := h.localOps.trans (Nat.mul_le_mul_left _ hs.2.1)
  have hswap := h.swap.trans (Nat.mul_le_mul_left _ hs.2.1)
  have hp := load_pos n k
  have hb := (h.build.trans hg.2).trans (Nat.le_mul_of_pos_left _ hp)
  have hj := ((h.generate.trans hg.1).trans hs.2.1).trans (Nat.le_mul_of_pos_left _ hp)
  have he : T.scan+T.build+T.generate+T.swap+T.localOps ≤ factor n k * n.sqrt := by
    apply le_trans _ (Nat.mul_le_mul_right _ (small_load n k))
    rw [Nat.mul_assoc]
    have hi := h.scan
    omega
  have htr := finite_transform ha hs hl h
  have hm : ((T.scan:ℝ)+T.build+T.generate+T.swap+T.localOps) ≤ factor n k*(n.sqrt:ℝ) := by
    exact_mod_cast he
  have ho : (T.outside:ℝ) ≤ factor n k * (width n S:ℝ) := by
    exact_mod_cast h.outside.trans (Nat.mul_le_mul_right _
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 5)).trans (small_load n k)))
  unfold Counts.total amount
  rw [Nat.cast_sum] at htr
  push_cast
  linarith

theorem variable_resolution (k K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p d L S (D : Design p d n L S) (α : ℝ) (T : Counts),
      (1:ℝ)/2 ≤ α → Resolution n S → Smooth n L → Fits D α k K T →
      (T.total n:ℝ) ≤ factor n k * amount n S α := by
  filter_upwards [generation_ready K] with n hn
  exact fun _ _ _ _ D _ _ ha hs hl h => variable_finite ha hs hl h (hn _ _ _ _ D hl)

theorem amount_bound {a d : ℕ} (hb : 0 < d) (ha : a ≤ d)
    (hs : Resolution n (balanced n a d)) (hβ : β = (a:ℝ)/d) :
    amount n (balanced n a d) (1/2+2*β) ≤ 45*n.sqrt*(H n:ℝ)^β := by
  have he := balance_finite hs hb ha hβ
  have hp : 0 ≤ β := by rw [hβ]; positivity
  have hge := mul_le_mul_of_nonneg_left (Real.one_le_rpow (one_height n) hp)
    (Nat.cast_nonneg (α:=ℝ) n.sqrt)
  unfold amount
  rw [show (1:ℝ)/2+2*β-1/2 = 2*β by ring]
  linarith

theorem amount_equal_width (hn : 32 ≤ n.sqrt) (ha : (1:ℝ)/2 ≤ α) :
    amount n n.sqrt α ≤ 38*n.sqrt*(H n:ℝ)^(α-1/2) := by
  have hs : Resolution n n.sqrt := ⟨hn,le_rfl,Nat.le_mul_of_pos_left _ (H_pos n)⟩
  have he := window_bound (D:=1) hs (by simp)
  rw [Nat.mul_one] at he
  have hw : (width n n.sqrt:ℝ) ≤ 36*(n.sqrt:ℝ) := by exact_mod_cast he
  have hge := mul_le_mul_of_nonneg_left (Real.one_le_rpow (one_height n) (sub_nonneg.mpr ha))
    (Nat.cast_nonneg (α:=ℝ) n.sqrt)
  unfold amount
  linarith

end BSV2.Cost

