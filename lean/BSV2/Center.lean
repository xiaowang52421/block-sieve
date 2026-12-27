import BSV2.Grid
import BSV2.Strata

/-! Additive bins and a short exact correction. All coefficient rings may have zero divisors. -/
namespace BSV2
open Finset
variable {R : Type*} [CommRing R]
variable {n S t v : ℕ}

def bins (I : Finset ℕ) (A : ℕ → ℕ) (f : ℕ → R) (i : ℕ) :=
  ∑ x ∈ I with A x = i, f x

theorem bins_pair {I J : Finset ℕ} {A : ℕ → ℕ} (f w : ℕ → R) (h : ∀ x ∈ I, A x ∈ J) :
    (∑ i ∈ J, bins I A f i * w i) = ∑ x ∈ I, f x * w (A x) := by
  rw [← sum_fiberwise_of_maps_to h (fun x => f x * w (A x))]
  apply sum_congr rfl
  intro i _
  unfold bins
  rw [sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]

def plusMul (F G : ℕ → R) (k : ℕ) :=
  ∑ i ∈ range (k+1), F i * G (k-i)

theorem plusMul_pair (F G w : ℕ → R) {J K : ℕ} (hK : 2*J ≤ K)
    (hF : ∀ i, J ≤ i → F i = 0) (hG : ∀ j, J ≤ j → G j = 0) :
    ∑ k ∈ range K, plusMul F G k * w k =
      ∑ i ∈ range J, ∑ j ∈ range J, F i * G j * w (i+j) := by
  have eq (k : ℕ) (hk : k ∈ range K) :
      plusMul F G k * w k =
        ∑ i ∈ range K, ∑ j ∈ range K, if i+j=k then F i * G j * w k else 0 := by
    unfold plusMul
    rw [sum_mul]
    have hlt := mem_range.mp hk
    refine sum_subset_zero_on_sdiff (range_mono hlt) ?_ ?_
    · intro i hi
      have h := (mem_sdiff.mp hi).2
      rw [mem_range] at h
      exact sum_eq_zero (fun _ _ => ite_eq_right (by omega))
    · intro i hi
      rw [mem_range] at hi
      have hh (j : ℕ) : i+j=k ↔ j=k-i := by omega
      simp only [hh]
      exact (sum_ite_eq_of_mem' _ _ (fun j => F i * G j * w k) (mem_range.mpr (by omega))).symm
  rw [sum_congr rfl eq, sum_comm]
  have hJK : J ≤ K := by omega
  symm
  refine sum_subset_zero_on_sdiff (range_mono hJK) ?_ ?_
  · intro i hi
    have h := (mem_sdiff.mp hi).2
    rw [mem_range] at h
    simp only [hF i (by omega), zero_mul, ite_self, sum_const_zero]
  · intro i hi
    rw [sum_comm]
    refine sum_subset_zero_on_sdiff (range_mono hJK) ?_ ?_
    · intro j hj
      have h := (mem_sdiff.mp hj).2
      rw [mem_range] at h
      simp only [hG j (by omega), mul_zero, zero_mul, ite_self, sum_const_zero]
    · intro j hj
      rw [mem_range] at hi hj
      exact (sum_ite_eq_of_mem _ _ (fun k => F i * G j * w k) (mem_range.mpr (by omega))).symm

def cap (n S : ℕ) := (H n + 3) * S

theorem A_lt_cap (L : Labels n S) {x : ℕ} (hx : x ∈ initial n.sqrt) : L.A x < cap n S :=
  (Nat.div_lt_iff_lt_mul L.posS).mp (Nat.lt_succ_of_le (L.high_A hx))

theorem C_lt_cap (L : Labels n S) {x : ℕ} (hx : x ∈ initial n.sqrt) : L.C x < cap n S :=
  (Nat.div_lt_iff_lt_mul L.posS).mp (Nat.lt_succ_of_le (L.high_C hx))

def hist (L : Labels n S) (f : ℕ → R) := bins (initial n.sqrt) L.A f

theorem hist_zero (L : Labels n S) (f : ℕ → R) {i : ℕ} (h : cap n S ≤ i) :
    hist L f i = 0 := by
  unfold hist bins
  refine sum_eq_zero fun x hx => ?_
  obtain ⟨hx', hi⟩ := mem_filter.mp hx
  exact False.elim ((A_lt_cap L hx').not_ge (hi.symm ▸ h))

def fastMain (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  ∑ k ∈ range (2*cap n S),
    plusMul (hist L f) (hist L g) k * (if k + L.C t ≤ cutoff n S then 1 else 0)

def mainPart (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt,
    if labelSum L x y t ≤ cutoff n S then f x*g y else 0

theorem fastMain_eq (L : Labels n S) (f g : ℕ → R) (t : ℕ) :
    fastMain L f g t = mainPart L f g t := by
  let w (k : ℕ) : R := if k + L.C t ≤ cutoff n S then 1 else 0
  have h : ∀ x ∈ initial n.sqrt, L.A x ∈ range (cap n S) :=
    fun _ hx => mem_range.mpr (A_lt_cap L hx)
  unfold fastMain
  rw [plusMul_pair _ _ w le_rfl (fun _ h => hist_zero L f h) (fun _ h => hist_zero L g h)]
  simp only [mul_assoc, ← mul_sum]
  unfold hist
  rw [bins_pair f (fun i => ∑ j ∈ range (cap n S), bins (initial n.sqrt) L.A g j * w (i+j)) h]
  unfold mainPart
  apply sum_congr rfl
  intro x _
  rw [bins_pair g (fun j => w (L.A x + j)) h]
  simp only [w, mul_sum, mul_ite, mul_one, mul_zero, labelSum]
  rfl

/-- The condition used by short products depends only on the three residues. -/
def useTag (L : Labels n S) (x y t : ℕ) :=
  residue (L.A x%64) (L.A y%64) (L.C t%64) (cutoff n S%64)

instance (L : Labels n S) (x y t : ℕ) : Decidable (useTag L x y t) := by
  unfold useTag
  infer_instance

def fixAt (L : Labels n S) (f g : ℕ → R) (t v : ℕ) :=
  ∑ x ∈ initial n.sqrt, ∑ y ∈ initial n.sqrt,
    if x*y*t = v ∧ useTag L x y t then f x*g y else 0

def fixAll (L : Labels n S) (f g : ℕ → R) (t : ℕ) :=
  ∑ v ∈ window n S, fixAt L f g t v

theorem point_split (L : Labels n S) {x y : ℕ} (hx : x ∈ initial n.sqrt)
    (hy : y ∈ initial n.sqrt) (ht : t ∈ initial n.sqrt) (a : R) :
    (if labelSum L x y t ≤ cutoff n S then a else 0) +
      (∑ v ∈ window n S, if x*y*t = v ∧ useTag L x y t then a else 0) =
      if x*y*t ≤ n then a else 0 := by
  have he : (∑ v ∈ window n S, if x*y*t = v ∧ useTag L x y t then a else 0) =
      if x*y*t ∈ window n S then (if useTag L x y t then a else 0) else 0 := by
    simp only [ite_and]
    exact sum_ite_eq _ _ (fun _ => if useTag L x y t then a else 0)
  rw [he]
  by_cases h : x*y*t ∈ window n S
  · have h' : useTag L x y t ↔ cutoff n S < labelSum L x y t := L.mask hx hy ht h
    rw [ite_eq_left h, ite_eq_left (mem_Ioc.mp h).2]
    simp only [h']
    split_ifs <;> first | omega | simp
  · rw [ite_eq_right h, add_zero]
    by_cases hc : x*y*t ≤ n
    · have hle : x*y*t ≤ n-width n S := le_of_not_gt (fun a => h (mem_Ioc.mpr ⟨a,hc⟩))
      rw [ite_eq_left (L.complete_away hx hy ht hle), ite_eq_left hc]
    · rw [ite_eq_right (fun a => hc (L.sound hx hy ht a)), ite_eq_right hc]

theorem core_exact (L : Labels n S) (f g : ℕ → R) (ht : t ∈ initial n.sqrt) :
    fastMain L f g t + fixAll L f g t = core n f g t := by
  rw [fastMain_eq]
  unfold mainPart fixAll fixAt core
  rw [sum_comm (s := window n S), ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [sum_comm (s := window n S), ← sum_add_distrib]
  exact sum_congr rfl (fun _ hy => point_split L hx hy ht _)

end BSV2

