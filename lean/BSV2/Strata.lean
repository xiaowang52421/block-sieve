import BSV2.Labels

/-! Bounds on occupied addresses, including the third coordinate. -/
namespace BSV2
open Finset
variable {x n S j a N : ℕ}

def layers (n S : ℕ) (A : ℕ → ℕ) (j : ℕ) :=
  (initial n.sqrt).filter (fun x => A x/S = j)

def deficit (N j : ℕ) := Nat.log 2 N - j - 2

theorem index_bound (hx : 0 < x) (hs : 0 < S) (ha : (S:ℝ)*Real.logb 2 x ≤ a)
    (hj : a / S = j) : x < 2^(j+1) := by
  have h := Nat.lt_mul_div_succ a hs
  rw [hj] at h
  have hh : (a:ℝ) < S*((j:ℝ)+1) := by exact_mod_cast h
  have hl := lt_of_mul_lt_mul_left (ha.trans_lt hh) (Nat.cast_nonneg (α:=ℝ) S)
  have he := (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ) < 2)
    (by positivity : (0:ℝ) < x)).mp hl
  rw [← Nat.cast_add_one, Real.rpow_natCast] at he
  exact_mod_cast he

theorem digit_upper (hs : 1 < S)
    (ha : (a:ℝ) ≤ S*((H n:ℝ)+1)+2) : a/S ≤ H n + 2 := by
  have hr : a ≤ S*(H n + 1)+2 := by exact_mod_cast ha
  by_contra! h
  have hb := (Nat.le_div_iff_mul_le (show 0 < S by omega)).mp h
  rw [Nat.mul_comm] at hb
  nlinarith

theorem layer_bound (A : ℕ → ℕ) (hx : ∀ x ∈ initial n.sqrt, (S:ℝ)*Real.logb 2 x ≤ A x)
    (hs : 0 < S) : (layers n S A j).card ≤ 2^(j+1) := by
  suffices layers n S A j ⊆ range (2^(j+1)) by simpa using card_le_card this
  intro x hi
  obtain ⟨hh,hj⟩ := mem_filter.mp hi
  exact mem_range.mpr (index_bound (mem_initial.mp hh).1 hs (hx x hh) hj)

namespace Labels
variable (L : Labels n S)

theorem layer_C_lower (hx : x ∈ initial n.sqrt) : (S:ℝ)*Real.logb 2 x ≤ L.C x := by
  apply le_trans _ (L.errC _ hx).1
  have h := mul_le_mul_of_nonneg_left (log_n_bounds L.posN).2.le (Nat.cast_nonneg (α:=ℝ) S)
  unfold cutoff
  push_cast
  linarith

theorem support_A (j : ℕ) : (layers n S L.A j).card ≤ 2^(j+1) :=
  layer_bound L.A (fun _ h => (L.errA _ h).1) L.posS

theorem support_C (j : ℕ) : (layers n S L.C j).card ≤ 2^(j+1) :=
  layer_bound L.C (fun _ h => L.layer_C_lower h) L.posS

theorem high_A (hx : x ∈ initial n.sqrt) : L.A x / S ≤ H n + 2 := by
  have h : (x:ℝ) ≤ n.sqrt := by exact_mod_cast (mem_initial.mp hx).2
  have hx' := (mem_initial.mp hx).1
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  refine digit_upper (by have := L.small; omega) ((L.errA _ hx).2.trans ?_)
  have b := size_upper L.posN
  gcongr
  linarith

theorem high_C (hx : x ∈ initial n.sqrt) : L.C x / S ≤ H n + 2 := by
  have h : (x:ℝ) ≤ n.sqrt := by exact_mod_cast (mem_initial.mp hx).2
  have hx' := (mem_initial.mp hx).1
  have a := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  refine digit_upper (by have := L.small; omega) ((L.errC _ hx).2.trans ?_)
  have b : 2*(H n:ℝ) + (Real.logb 2 x - Real.logb 2 n) ≤ H n + 1 := by
    linarith [size_lower L.posN,(log_n_bounds L.posN).1]
  have h' := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) S)
  unfold cutoff
  push_cast
  linarith

end Labels

theorem deficit_bound (I : Finset ℕ) (hI : I.card ≤ N) (hj : I.card ≤ 2^(j+1)) :
    I.card * 2^(deficit N j) ≤ N := by
  by_cases h : deficit N j = 0
  · simpa [h] using hI
  have a : j + 1 + deficit N j ≤ Nat.log 2 N := by unfold deficit at *; omega
  have hp : N ≠ 0 := by
    intro hn
    simp [hn, deficit] at h
  exact (Nat.mul_le_mul_right _ hj).trans (by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) a).trans (Nat.pow_log_le_self 2 hp))

theorem occupied_bound {A : ℕ → ℕ} (addr : ℕ → ℕ)
    (ha : ∀ x ∈ initial n.sqrt, addr x < N) (hj : (layers n S A j).card ≤ 2^(j+1)) :
    ((layers n S A j).image addr).card * 2^(deficit N j) ≤ N := by
  apply deficit_bound _ _ (card_image_le.trans hj)
  suffices (layers n S A j).image addr ⊆ range N by simpa using card_le_card this
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (ha _ (mem_filter.mp hx).1)

end BSV2

