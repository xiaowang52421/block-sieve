import BSV2.LunaRateHitPaperNumbers

/-! Literal localization with consecutive dyadic blocks. -/
namespace BSV2.SparseCount.PaperHit
open Finset
noncomputable section

variable {G H ell b : ℕ} {I : Fin G → Type}

theorem root_is_least (hb : 0 < b) :
    rootThreshold G ell b ≤ ((2^(root G ell b):ℕ):ℝ) ∧
    ∀ j : ℕ, rootThreshold G ell b ≤ ((2^j:ℕ):ℝ) →
      2^(root G ell b) ≤ (2:ℕ)^j := by
  refine ⟨(root_le_iff hb _).mp le_rfl, ?_⟩
  intro j hj
  exact Nat.pow_le_pow_right (by decide) ((root_le_iff hb j).mpr hj)

/-- Number of hits at length d, using the real threshold of the paper. -/
def paperCount (w : ∀ i, I i → ℤ) (ell d : ℕ) (x : Address I) : ℕ :=
  ((range (G/d)).filter fun j =>
    cutoff ell d < (score w (chunk G d j) x : ℝ)).card

theorem active_eq_paperCount (w : ∀ i, I i → ℤ) (x : Address I) (ell d : ℕ) :
    (active w ell d x).card = paperCount w ell d x := by
  unfold active paperCount
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  rw [hit_threshold]

variable [∀ i, Fintype (I i)]

/-- The paper's smallest dyadic scale is the only root needed for the
localization argument. The real fit condition is the sparse case. -/
theorem hit_paper (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I)
    (he : 0 < ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q)
    (hfit : rootThreshold G ell b ≤ (G:ℝ))
    (hx : (b:ℤ) < score w univ x) :
    ∃ d : ℕ, (∃ i : ℕ, d = 2^i) ∧ 2 ≤ d ∧ d ≤ 2^(root G ell b) ∧
      required ell b d ≤ paperCount w ell d x := by
  have hr : 2^(root G ell b) ≤ G := by
    obtain ⟨q,hq⟩ := hpow
    have hq' : root G ell b ≤ q := (root_le_iff hb q).mpr (by
      simpa only [← hq] using hfit)
    exact (Nat.pow_le_pow_right (by decide) hq').trans_eq hq.symm
  obtain ⟨i,hi⟩ := exceptional_located w hw x he hb hH hG hpow hr hx
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  refine ⟨2^i, ⟨i,rfl⟩, ?_, Nat.pow_le_pow_right (by decide) hi', ?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) hi : 2^1 ≤ 2^i)
  · rw [required_eq he hb (by positivity), ← active_eq_paperCount]
    exact hk

end
end BSV2.SparseCount.PaperHit

