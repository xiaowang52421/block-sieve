import BSV2.SparseCountRecovery

/-!
Charge the two dense phases of each scan separately. In the second phase
the volume is exactly the cardinality of a subset of the dependent grid.
-/
namespace BSV2.SparseCount
open Finset Real
variable {G H ell d p q e j z N t : ℕ} {I : Fin G → Type} {α : ℝ} {F : ℕ → ℕ → ℕ}

theorem thin_linear (hH : 1 ≤ H) (ht : 1 ≤ t) (hz : z * H^t ≤ N) : z*H ≤ N := by
  have hp : H ≤ H^t := by simpa only [pow_one] using Nat.pow_le_pow_right hH ht
  exact (Nat.mul_le_mul_left _ hp).trans hz

theorem dense_first (hf : DenseLaw e ell q α F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hd : 1 ≤ d) (N : ℕ) :
    (F N d:ℝ) ≤ 2*(ell:ℝ)^q*e*N*(d:ℝ)^α := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : ((d:ℝ)+1)^α ≤ 2*(d:ℝ)^α :=
    power_product (by positivity) (by norm_num) (by positivity) (by linarith) ha ha'
  exact (hf N d).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))

theorem dense_rest (hf : DenseLaw e ell q α F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (hH : 1 ≤ H) (hG : G ≤ 2*H) (hd : 1 ≤ d) (hz : z*H ≤ N) :
    (F z (G-d):ℝ) ≤ 3*(ell:ℝ)^q*e*N*(d:ℝ)^α := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : ((G-d:ℕ):ℝ)+1 ≤ 3*H := by
    exact_mod_cast (by omega : G-d+1 ≤ 3*H)
  have h1 : (((G-d:ℕ):ℝ)+1)^α ≤ 3*H :=
    (rpow_le_self_of_one_le (by simp) ha').trans ht
  have hz' : (z:ℝ)*H ≤ N := by exact_mod_cast hz
  calc
    _ ≤ (ell:ℝ)^q*e*z*(3*H) :=
      (hf z (G-d)).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = 3*(ell:ℝ)^q*e*(z*H) := by ring
    _ ≤ 3*(ell:ℝ)^q*e*N := mul_le_mul_of_nonneg_left hz' (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_rpow hd' ha)

variable [∀ i, Fintype (I i)]

def scan (F : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ) (ell d j : ℕ) :=
  F (Fintype.card (Address I)) d + F (hits w (chunk G d j) ell).card (G-d)

def scanWork (F : ℕ → ℕ → ℕ) (w : ∀ i, I i → ℤ) (ell d p : ℕ) :=
  extDegree p (G/d) * ∑ j ∈ range (G/d), scan F w ell d j

theorem scan_le (hf : DenseLaw e ell q α F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : 1 ≤ H) (hh : H ≤ 2^ell)
    (hG : G ≤ 2*H) (hd : 1 ≤ d) (hj : j < G/d) :
    (scan F w ell d j:ℝ) ≤
      5*(ell:ℝ)^q*e*Fintype.card (Address I)*(d:ℝ)^α := by
  have hchunk : 0 < (chunk G d j).card := (chunk_card hd hj).symm ▸ hd
  have hz := thin_linear hH (by decide : 1 ≤ 500) (hits_small hh w hw _ hchunk)
  rw [scan,Nat.cast_add]
  exact (add_le_add (dense_first hf ha ha' hd _) (dense_rest hf ha ha' hH hG hd hz)).trans_eq
    (by ring)

theorem scanWork_le (hf : DenseLaw e ell q α F) (ha : 0 ≤ α) (ha' : α ≤ 1)
    (w : ∀ i, I i → ℤ) (hw : Balanced w) (hH : 1 ≤ H) (hh : H < 2^ell)
    (he : 1 ≤ ell) (hG : G ≤ 2*H) (hd : 1 ≤ d) (hp : 2 ≤ p) :
    (scanWork F w ell d p:ℝ) ≤
      10*(ell:ℝ)^(q+1)*e*Fintype.card (Address I)*((G/d:ℕ):ℝ)*(d:ℝ)^α := by
  have hs : G/d ≤ 2*H := (Nat.div_le_self ..).trans hG
  have hu : (extDegree p (G/d):ℝ) ≤ 2*ell := by
    exact_mod_cast (extDegree_le hp hh hs).trans (by omega : ell+1 ≤ 2*ell)
  rw [scanWork,Nat.cast_mul,Nat.cast_sum]
  calc
    _ ≤ 2*(ell:ℝ)*∑ _j ∈ range (G/d), 5*(ell:ℝ)^q*e*Fintype.card (Address I)*(d:ℝ)^α := by
      refine mul_le_mul hu (sum_le_sum fun j hj =>
        scan_le hf ha ha' w hw hH hh.le hG hd (mem_range.mp hj)) ?_ (by positivity)
      exact sum_nonneg fun _ _ => by positivity
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range,pow_succ]; ring

end BSV2.SparseCount
