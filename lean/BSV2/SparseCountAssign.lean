import BSV2.SparseCountLocator

/-!
Deterministic routing by sign and least qualifying scale. The returned row
sets have a directly usable cardinality bound and exactly k distinct first hits.
-/
namespace BSV2.SparseCount
open Finset
variable {G H ell i j b d k : ℕ} {I : Fin G → Type}

def validScales (G ell b : ℕ) :=
  (Icc 1 (root G ell b)).filter fun i => need ell b (2^i) ≤ G/(2^i)

theorem mem_validScales :
    i ∈ validScales G ell b ↔ (1 ≤ i ∧ i ≤ root G ell b) ∧ need ell b (2^i) ≤ G/(2^i) := by
  rw [validScales,mem_filter,mem_Icc]

theorem validScales_card (hH : H < 2^ell) (hG : G ≤ 2*H) (hr : 2^root G ell b ≤ G) :
    (validScales G ell b).card ≤ ell := by
  refine (card_filter_le ..).trans ?_
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact depth_le hH hG hr

theorem validScale_length (hi : i ∈ validScales G ell b) :
    2^i ≤ G := by
  have hneed := need_pos ell b (2^i)
  have h1 : 1 ≤ G/(2^i) := hneed.trans_le (mem_validScales.mp hi).2
  simpa only [one_mul] using (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^i)).mp h1

theorem validScale_rows (hi : i ∈ validScales G ell b) :
    0 < G/(2^i) := (need_pos ..).trans_le (mem_validScales.mp hi).2

theorem scale_valid {w : ∀ i, I i → ℤ} {x : Address I} (hi : i ∈ scales w ell b x) :
    i ∈ validScales G ell b := by
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,(hk.trans (card_filter_le _ _)).trans_eq (card_range _)⟩

def signed (w : ∀ i, I i → ℤ) (neg : Bool) :=
  if neg then (fun i x => -w i x) else w

theorem signed_false (w : ∀ i, I i → ℤ) : signed w false = w := rfl
theorem signed_true (w : ∀ i, I i → ℤ) : signed w true = fun i x => -w i x := rfl

variable [∀ i, Fintype (I i)]

theorem signed_balanced (w : ∀ i, I i → ℤ) (hw : Balanced w) (neg : Bool) :
    Balanced (signed w neg) := by
  cases neg
  · exact hw
  · exact balanced_neg hw

def assigned (w : ∀ i, I i → ℤ) (ell b i : ℕ) :=
  (above w univ b).filter fun x => firstScale w ell b x = i

theorem mem_assigned {w : ∀ i, I i → ℤ} {x : Address I} :
    x ∈ assigned w ell b i ↔ (b:ℤ) < score w univ x ∧ firstScale w ell b x = i := by
  simp [assigned,above]

theorem assigned_scale {w : ∀ i, I i → ℤ} {x : Address I}
    (hi : 1 ≤ i) (hx : x ∈ assigned w ell b i) : i ∈ scales w ell b x := by
  have he := (mem_assigned.mp hx).2
  by_cases hs : (scales w ell b x).Nonempty
  · rw [← he]
    exact firstScale_mem w x hs
  · rw [firstScale,dite_eq_right hs] at he
    omega

theorem assigned_subset (w : ∀ i, I i → ℤ) (ell b : ℕ) (hi : 1 ≤ i) :
    assigned w ell b i ⊆ selectedRows w ell (2^i) (need ell b (2^i)) := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (assigned_scale hi hx)).2⟩

theorem assigned_le (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : H ≤ 2^ell)
    (b : ℕ) (hi : 1 ≤ i) :
    (assigned w ell b i).card * need ell b (2^i) * H^500 ≤
      (G/2^i)*Fintype.card (Address I) := by
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (card_le_card (assigned_subset w ell b hi)))).trans ?_
  exact selectedRows_le w hw hH (by positivity) _

theorem assigned_hits (w : ∀ i, I i → ℤ) {x : Address I} (hi : 1 ≤ i)
    (hx : x ∈ assigned w ell b i) :
    let ys := firstHits w ell (2^i) (need ell b (2^i)) x
    ys.length = need ell b (2^i) ∧ ys.Nodup ∧
      ∀ j ∈ ys, j < G/2^i ∧ x ∈ hits w (chunk G (2^i) j) ell := by
  have hk := (mem_filter.mp (assigned_scale hi hx)).2
  refine ⟨firstHits_length w x hk,firstHits_nodup ..,?_⟩
  intro j hj
  have ha := firstHits_mem w x hj
  have hu := mem_range.mp (mem_filter.mp ha).1
  exact ⟨hu,(active_iff w ell x (by positivity) hu).mp ha⟩

theorem assign_valid (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (he : 1 ≤ ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q) (hr : 2^root G ell b ≤ G)
    {x : Address I} (hx : x ∈ above w univ b) :
    firstScale w ell b x ∈ validScales G ell b :=
  scale_valid (firstScale_mem w x
    (exceptional_located w hw x he hb hH hG hpow hr (mem_filter.mp hx).2))

theorem assigned_sum {R : Type} [AddCommMonoid R] (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (he : 1 ≤ ell) (hb : 0 < b) (hH : H < 2^ell) (hG : G ≤ 2*H)
    (hpow : ∃ q : ℕ, G = 2^q) (hr : 2^root G ell b ≤ G) (f : Address I → R) :
    (∑ i ∈ validScales G ell b, ∑ x ∈ assigned w ell b i, f x) =
      ∑ x ∈ above w univ b, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => assign_valid w hw he hb hH hG hpow hr hx) f

def abnormal (P : Layer I) (b : ℕ) :=
  (univ : Finset (Address I)).filter fun x => ¬ P.normal b x

theorem abnormal_iff {P : Layer I} (hs : P.shear = true) {x : Address I} :
    x ∈ abnormal P b ↔ x ∈ above P.w univ b ∨ x ∈ above (signed P.w true) univ b := by
  simp only [abnormal,mem_filter,mem_univ,true_and,Layer.normal,hs,forall_const,above,
    signed_true,score_neg]
  omega

theorem abnormal_empty {P : Layer I} (hs : P.shear = false) (b : ℕ) :
    abnormal P b = ∅ := by
  ext x
  simp [abnormal,Layer.mono_normal hs]

theorem abnormal_sum {R : Type} [AddCommMonoid R] {P : Layer I} (hs : P.shear = true)
    (b : ℕ) (f : Address I → R) :
    (∑ x ∈ abnormal P b, f x) =
      (∑ x ∈ above P.w univ b, f x) + ∑ x ∈ above (signed P.w true) univ b, f x := by
  classical
  have he : abnormal P b = above P.w univ b ∪ above (signed P.w true) univ b := by
    ext x
    rw [abnormal_iff hs,mem_union]
  rw [he,sum_union]
  refine disjoint_left.mpr fun x hx hy => ?_
  rw [above,mem_filter] at hx
  rw [above,mem_filter,signed_true,score_neg] at hy
  omega

end BSV2.SparseCount
