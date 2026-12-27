import BSV2.SparseCountDense

/-!
Coding over an extension of size at least s. The multipoint evaluation
budget sums over all levels of an explicitly padded product/remainder tree.
-/
namespace BSV2.SparseCount
open Finset
variable {H ell q s p i u x : ℕ}

def extDegree (p s : ℕ) := max 1 (Nat.clog p s)

theorem extDegree_pos (p s : ℕ) : 0 < extDegree p s := le_max_left 1 (Nat.clog p s)

theorem extDegree_cover (hp : 2 ≤ p) (s : ℕ) : s ≤ p^extDegree p s :=
  (Nat.le_pow_clog hp s).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem extDegree_le (hp : 2 ≤ p) (hH : H < 2^ell) (hs : s ≤ 2*H) :
    extDegree p s ≤ ell+1 := by
  apply max_le (by omega)
  rw [Nat.clog_le_iff_le_pow hp]
  exact (show s ≤ 2^(ell+1) by rw [pow_succ]; omega).trans (Nat.pow_le_pow_left hp _)

theorem extDegree_size (hp : 2 ≤ p) (hs : 1 ≤ s) : p^extDegree p s ≤ p*s := by
  by_cases h : 1 < s
  · have hc := Nat.clog_pos hp h
    have ht := (Nat.pow_pred_clog_lt_self p h).le
    rw [extDegree,max_eq_right hc]
    calc
      _ = p*p^((Nat.clog p s).pred) := by
        rw [← pow_succ',show (Nat.clog p s).pred + 1 = Nat.clog p s from Nat.succ_pred_eq_of_pos hc]
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  · have h0 : Nat.clog p s ≤ 0 :=
      (Nat.clog_le_iff_le_pow hp).mpr (by rw [pow_zero]; omega)
    rw [extDegree,max_eq_left (by omega),pow_one]
    exact Nat.le_mul_of_pos_right _ hs

/-- Monic polynomials are enumerated by their coefficient words. -/
abbrev Monics (p u : ℕ) := Fin u → Fin p

theorem monics_card (p u : ℕ) : Fintype.card (Monics p u) = p^u := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

def trials (p u : ℕ) := ∑ _f : Monics p u, ∑ i ∈ range u, ∑ _g : Monics p i, (u+1)^2

theorem trials_le (hp : 2 ≤ p) (u : ℕ) : trials p u ≤ p^u*u*p^u*(u+1)^2 := by
  simp only [trials,sum_const,card_univ,monics_card,smul_eq_mul]
  calc
    _ ≤ p^u*∑ _i ∈ range u, p^u*(u+1)^2 := by
      exact Nat.mul_le_mul_left _ (sum_le_sum fun i hi => Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by omega) (mem_range.mp hi).le))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring

/-- A bound on work at a product/remainder node, including extension
coordinate expansion. The second argument is the padded coefficient count. -/
def NodeLaw (H ell q : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ u ≤ 2*ell, ∀ x, 1 ≤ x → x ≤ 4*H+1 → f u x ≤ ell^q*x

def levelWork (f : ℕ → ℕ → ℕ) (u s i : ℕ) :=
  ∑ _j ∈ range (2^(Nat.clog 2 s-i)), f u (2^i+1)

def treeWork (f : ℕ → ℕ → ℕ) (u s : ℕ) :=
  ∑ i ∈ range (Nat.clog 2 s+1), levelWork f u s i

theorem tree_width (hs : 1 ≤ s) (hi : i ≤ Nat.clog 2 s) :
    2^(Nat.clog 2 s-i)*(2^i+1) ≤ 4*s := by
  have hpos : 0 < (2:ℕ)^i := by positivity
  calc
    _ ≤ 2^(Nat.clog 2 s-i)*(2^i*2) := Nat.mul_le_mul_left _ (by omega)
    _ = padded s * 2 := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hi]; rfl
    _ ≤ 2*s*2 := Nat.mul_le_mul_right _ (padded_le hs le_rfl)
    _ = _ := by ring

theorem levelWork_le {f : ℕ → ℕ → ℕ} (hf : NodeLaw H ell q f)
    (hu : u ≤ 2*ell) (hs : 1 ≤ s) (hs' : s ≤ 2*H) (hi : i ≤ Nat.clog 2 s) :
    levelWork f u s i ≤ 4*ell^q*s := by
  have h1 : 2^i ≤ 4*H :=
    (Nat.pow_le_pow_right (by decide) hi).trans
      ((padded_le hs le_rfl).trans (by omega))
  rw [levelWork,sum_const,card_range,smul_eq_mul]
  calc
    _ ≤ 2^(Nat.clog 2 s-i) * (ell^q * (2^i+1)) :=
      Nat.mul_le_mul_left _ (hf u hu _ (Nat.le_add_left 1 _) (Nat.succ_le_succ h1))
    _ = ell^q * (2^(Nat.clog 2 s-i)*(2^i+1)) := Nat.mul_left_comm .. 
    _ ≤ ell^q*(4*s) := Nat.mul_le_mul_left _ (tree_width hs hi)
    _ = _ := by ring

theorem treeWork_le {f : ℕ → ℕ → ℕ} (hf : NodeLaw H ell q f)
    (hu : u ≤ 2*ell) (he : 1 ≤ ell) (hH : H < 2^ell)
    (hs : 1 ≤ s) (hs' : s ≤ 2*H) :
    treeWork f u s ≤ 12*ell^(q+1)*s := by
  have ht := extDegree_le (by decide : 2 ≤ 2) hH hs'
  have hh : Nat.clog 2 s+1 ≤ 3*ell := by unfold extDegree at ht; omega
  calc
    _ ≤ ∑ _i ∈ range (Nat.clog 2 s+1), 4*ell^q*s :=
      sum_le_sum fun i hi => levelWork_le hf hu hs hs' (Nat.le_of_lt_succ (mem_range.mp hi))
    _ ≤ 3*ell*(4*ell^q*s) := by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hh
    _ = _ := by rw [pow_succ]; ring

def encodeWork (f : ℕ → ℕ → ℕ) (N e p s : ℕ) := N*e*treeWork f (extDegree p s) s

theorem encodeWork_le {f : ℕ → ℕ → ℕ} (hf : NodeLaw H ell q f)
    (hp : 2 ≤ p) (he : 1 ≤ ell) (hH : H < 2^ell)
    (hs : 1 ≤ s) (hs' : s ≤ 2*H) (N e : ℕ) :
    encodeWork f N e p s ≤ 12*ell^(q+1)*e*N*s := by
  have hu : extDegree p s ≤ 2*ell := (extDegree_le hp hH hs').trans (by omega)
  exact (Nat.mul_le_mul_left (N*e) (treeWork_le hf hu he hH hs hs')).trans_eq (by ring)

end BSV2.SparseCount
