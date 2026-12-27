import BSV2.LunaRateHitPaper
import BSV2.SparseCountAssign

/-! The multiscale counting estimates with the paper's real thresholds. -/
namespace BSV2.SparseCount.PaperHit
open Finset
noncomputable section

variable {G H ell b d : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

def paperBlock (w : ∀ i, I i → ℤ) (ell : ℕ) (J : Finset (Fin G)) :=
  (univ : Finset (Address I)).filter fun x => cutoff ell J.card < (score w J x : ℝ)

theorem hits_eq_paperBlock (w : ∀ i, I i → ℤ) (ell : ℕ) (J : Finset (Fin G)) :
    hits w J ell = paperBlock w ell J := by
  ext x
  simp only [hits, above, paperBlock, mem_filter, mem_univ, true_and]
  exact hit_threshold ell J.card (score w J x)

theorem paperBlock_le (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : H ≤ 2^ell)
    (J : Finset (Fin G)) (hJ : 0 < J.card) :
    (paperBlock w ell J).card * H^500 ≤ Fintype.card (Address I) := by
  rw [← hits_eq_paperBlock]
  exact hits_small hH w hw J hJ

def paperSelected (w : ∀ i, I i → ℤ) (ell b d : ℕ) :=
  (univ : Finset (Address I)).filter fun x => required ell b d ≤ paperCount w ell d x

theorem paperSelected_eq (w : ∀ i, I i → ℤ) (he : 0 < ell) (hb : 0 < b) (hd : 0 < d) :
    paperSelected w ell b d = selectedRows w ell d (need ell b d) := by
  ext x
  simp only [paperSelected, selectedRows, mem_filter, mem_univ, true_and]
  rw [required_eq he hb hd, active_eq_paperCount]

/-- Double-count the hits of each block at a fixed scale. -/
theorem paperSelected_le (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hH : H ≤ 2^ell) (he : 0 < ell) (hb : 0 < b) (hd : 0 < d) :
    (paperSelected w ell b d).card * required ell b d * H^500 ≤
      (G/d) * Fintype.card (Address I) := by
  rw [paperSelected_eq w he hb hd, required_eq he hb hd]
  exact selectedRows_le w hw hH hd _

def paperScales (w : ∀ i, I i → ℤ) (ell b : ℕ) (x : Address I) :=
  (Icc 1 (root G ell b)).filter fun i => required ell b (2^i) ≤ paperCount w ell (2^i) x

omit [∀ i, Fintype (I i)] in
theorem paperScales_eq (w : ∀ i, I i → ℤ) (he : 0 < ell) (hb : 0 < b) (x : Address I) :
    paperScales w ell b x = scales w ell b x := by
  ext i
  simp only [paperScales, scales, mem_filter, required_eq he hb (by positivity : 0 < (2:ℕ)^i),
    active_eq_paperCount]

theorem paperScales_located (w : ∀ i, I i → ℤ) (hw : Balanced w) (x : Address I)
    (he : 0 < ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q) (hr : 2^(root G ell b) ≤ G)
    (hx : (b:ℤ) < score w univ x) :
    firstScale w ell b x ∈ paperScales w ell b x ∧
      ∀ i ∈ paperScales w ell b x, firstScale w ell b x ≤ i := by
  rw [paperScales_eq w he hb]
  have hn := exceptional_located w hw x he hb hH hG hpow hr hx
  exact ⟨firstScale_mem w x hn, fun i hi => firstScale_min w x hi⟩

/-- Summing over the least qualifying scale partitions the exceptional rows. -/
theorem paper_partition_sum {R : Type} [AddCommMonoid R] (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (he : 0 < ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q) (hr : 2^(root G ell b) ≤ G) (f : Address I → R) :
    (∑ i ∈ validScales G ell b, ∑ x ∈ assigned w ell b i, f x) =
      ∑ x ∈ above w univ b, f x :=
  assigned_sum w hw he hb hH hG hpow hr f

end
end BSV2.SparseCount.PaperHit

