import BSV2.SparseCountMoment

/-!
Actual consecutive blocks of the padded finite set of axes. The rows
returned by a block are counted across all assignments of the other axes.
-/
namespace BSV2.SparseCount
open Finset
variable {G H ell i j d k : ℕ} {I : Fin G → Type}

def chunk (G d j : ℕ) :=
  (univ : Finset (Fin G)).filter fun i => j*d ≤ i.val ∧ i.val < j*d+d

theorem chunk_end (hd : 0 < d) (hj : j < G/d) : j*d+d ≤ G := by
  rw [← Nat.succ_mul]
  exact (Nat.le_div_iff_mul_le hd).mp hj

theorem chunk_vals (hd : 0 < d) (hj : j < G/d) :
    (chunk G d j).image Fin.val = Ico (j*d) (j*d+d) := by
  ext z
  rw [mem_image,mem_Ico]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (mem_filter.mp hi).2
  · intro h
    exact ⟨⟨z,h.2.trans_le (chunk_end hd hj)⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem chunk_card (hd : 0 < d) (hj : j < G/d) : (chunk G d j).card = d := by
  rw [← card_image_of_injective _ Fin.val_injective,chunk_vals hd hj,Nat.card_Ico,Nat.add_sub_cancel_left]

def axisValue (w : ∀ i, I i → ℤ) (x : Address I) (a : ℕ) :=
  if ha : a < G then w ⟨a,ha⟩ (x ⟨a,ha⟩) else 0

def windowSum (f : ℕ → ℤ) (start length : ℕ) := ∑ a ∈ range length, f (start+a)

theorem axisValue_fin (w : ∀ i, I i → ℤ) (x : Address I) (i : Fin G) :
    axisValue w x i.val = w i (x i) := by simp [axisValue,i.isLt]

theorem total_score (w : ∀ i, I i → ℤ) (x : Address I) :
    score w univ x = ∑ a ∈ range G, axisValue w x a := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => (axisValue_fin w x i).symm

theorem score_chunk (w : ∀ i, I i → ℤ) (x : Address I) (hd : 0 < d) (hj : j < G/d) :
    score w (chunk G d j) x = windowSum (axisValue w x) (j*d) d := by
  calc
    _ = ∑ i ∈ chunk G d j, axisValue w x i.val :=
      sum_congr rfl fun i _ => (axisValue_fin w x i).symm
    _ = ∑ a ∈ Ico (j*d) (j*d+d), axisValue w x a := by
      rw [← chunk_vals hd hj,sum_image Fin.val_injective.injOn]
    _ = _ := by rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]; rfl

def active (w : ∀ i, I i → ℤ) (ell d : ℕ) (x : Address I) :=
  (range (G/d)).filter fun j => (line ell d:ℤ) < score w (chunk G d j) x

/-- Choose the first k hits in the fixed order of the chunks. -/
def firstHits (w : ∀ i, I i → ℤ) (ell d k : ℕ) (x : Address I) :=
  ((active w ell d x).sort (· ≤ ·)).take k

theorem firstHits_length (w : ∀ i, I i → ℤ) (x : Address I)
    (hk : k ≤ (active w ell d x).card) : (firstHits w ell d k x).length = k := by
  rw [firstHits,List.length_take,length_sort,min_eq_left hk]

theorem firstHits_nodup (w : ∀ i, I i → ℤ) (x : Address I) (ell d k : ℕ) :
    (firstHits w ell d k x).Nodup := (sort_nodup ..).sublist (List.take_sublist ..)

theorem firstHits_mem (w : ∀ i, I i → ℤ) (x : Address I)
    (hj : j ∈ firstHits w ell d k x) : j ∈ active w ell d x :=
  (mem_sort _).mp (List.mem_of_mem_take hj)

variable [∀ i, Fintype (I i)]

theorem axisValue_le {w : ∀ i, I i → ℤ} (hw : Balanced w) (x : Address I) (a : ℕ) :
    axisValue w x a ≤ 1 := by
  unfold axisValue
  split
  · exact (hw.unit ..).2
  · exact zero_le_one

def selectedRows (w : ∀ i, I i → ℤ) (ell d k : ℕ) :=
  (univ : Finset (Address I)).filter fun x => k ≤ (active w ell d x).card

theorem active_iff (w : ∀ i, I i → ℤ) (ell : ℕ) (x : Address I)
    (hd : 0 < d) (hj : j < G/d) :
    j ∈ active w ell d x ↔ x ∈ hits w (chunk G d j) ell := by
  rw [active,hits,above,mem_filter,mem_filter,mem_range,chunk_card hd hj]
  simp only [hj,true_and,mem_univ]

theorem sum_active (w : ∀ i, I i → ℤ) (ell : ℕ) (hd : 0 < d) :
    (∑ x : Address I, (active w ell d x).card) =
      ∑ j ∈ range (G/d), (hits w (chunk G d j) ell).card := by
  simp only [active,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [hits,above,sum_filter,chunk_card hd (mem_range.mp hj)]

theorem allHits_le (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hH : H ≤ 2^ell) (hd : 0 < d) :
    (∑ j ∈ range (G/d), (hits w (chunk G d j) ell).card) * H^500 ≤
      (G/d) * Fintype.card (Address I) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ _j ∈ range (G/d), Fintype.card (Address I) := by
      refine sum_le_sum fun j hj => hits_small hH w hw _ ?_
      rw [chunk_card hd (mem_range.mp hj)]
      exact hd
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

theorem selectedRows_le (w : ∀ i, I i → ℤ) (hw : Balanced w)
    (hH : H ≤ 2^ell) (hd : 0 < d) (k : ℕ) :
    (selectedRows w ell d k).card * k * H^500 ≤ (G/d) * Fintype.card (Address I) := by
  have ht : (selectedRows w ell d k).card * k ≤ ∑ x : Address I, (active w ell d x).card := by
    calc
      _ = ∑ _x ∈ selectedRows w ell d k, k := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ selectedRows w ell d k, (active w ell d x).card :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  rw [sum_active w ell hd] at ht
  exact (Nat.mul_le_mul_right _ ht).trans (allHits_le w hw hH hd)

theorem k_le_of_selected (w : ∀ i, I i → ℤ) {x : Address I}
    (hx : x ∈ selectedRows w ell d k) : k ≤ G/d :=
  ((mem_filter.mp hx).2.trans (card_filter_le _ _)).trans_eq (card_range _)

end BSV2.SparseCount
