import BSV2.ShortMultiply
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Polynomial.Reverse

/-! Polynomial and power-series semantics of the finite convolution circuit. -/
namespace BSV2.Poly
open Polynomial Finset
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {u d k : ℕ}

noncomputable def polynomial (x : Fin u → R) :=
  PowerSeries.trunc u (PowerSeries.mk (coefficient u x))

noncomputable def vector (u : ℕ) (p : R[X]) (i : Fin u) := p.coeff i.val
noncomputable def part (u : ℕ) (p : PowerSeries R) (i : Fin u) := PowerSeries.coeff i.val p

theorem poly_coeff (x : Fin u → R) (i : ℕ) : (polynomial x).coeff i = coefficient u x i := by
  rw [polynomial,PowerSeries.coeff_trunc,PowerSeries.coeff_mk]
  by_cases h : i < u
  · rw [ite_eq_left h]
  · simp [h,coefficient]

theorem poly_natural (x : Fin u → R) (hu : 0 < u) : (polynomial x).natDegree < u := by
  cases u with
  | zero => omega
  | succ u => exact PowerSeries.natDegree_trunc_lt _ _

@[simp] theorem vector_poly (x : Fin u → R) : vector u (polynomial x) = x := by
  funext i
  rw [vector,poly_coeff,coefficient_lt _ i.isLt]

theorem poly_vector {p : R[X]} (hp : p.natDegree < u) : polynomial (vector u p) = p := by
  ext i
  rw [poly_coeff,coefficient]
  split
  · rfl
  next h => exact (coeff_eq_zero_of_natDegree_lt (hp.trans_le (not_lt.mp h))).symm

theorem evaluate {p : R[X]} (hp : p.natDegree < u) (T : E) :
    aeval T p = ∑ i : Fin u, algebraMap R E (vector u p i)*T^i.val := by
  rw [aeval_def,eval₂_eq_sum_range]
  unfold vector
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap R E (p.coeff i)*T^i)]
  refine sum_subset (range_mono hp) fun i _ hi => ?_
  rw [mem_range] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),map_zero,zero_mul]

theorem series_low (A B : PowerSeries R) (k : Fin u) :
    PowerSeries.coeff k.val (A*B) = linearProduct u (part u A) (part u B)
      ⟨k.val,by omega⟩ := by
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold linearProduct part
  let g (i : ℕ) := ∑ j : Fin u, if i+j.val=k.val then
    PowerSeries.coeff i A * PowerSeries.coeff j.val B else 0
  change _ = ∑ i : Fin u, g i.val
  rw [Fin.sum_univ_eq_sum_range g]
  refine sum_subset_zero_on_sdiff (range_mono k.isLt) ?_ ?_
  · intro i hi
    have h := (mem_sdiff.mp hi).2
    rw [mem_range] at h
    exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  · intro i hi
    rw [mem_range] at hi
    let j : Fin u := ⟨k.val-i,by omega⟩
    unfold g
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · rw [ite_eq_left (show i+j.val=k.val by dsimp [j]; omega)]
    · intro t _ ht
      have he : t.val ≠ k.val-i := fun h => ht (Fin.ext h)
      rw [ite_eq_right (by omega)]

theorem multiply_low (A B : R[X]) (k : Fin u) :
    (A*B).coeff k.val = linearProduct u (vector u A) (vector u B) ⟨k.val,by omega⟩ := by
  have hv (P : R[X]) : part u (P:PowerSeries R) = vector u P :=
    funext fun _ => Polynomial.coeff_coe _ _
  have h := series_low (A:PowerSeries R) (B:PowerSeries R) k
  rwa [← Polynomial.coe_mul,Polynomial.coeff_coe,hv,hv] at h

theorem low_depends (A B C : PowerSeries R) (h : ∀ i < k, PowerSeries.coeff i B =
    PowerSeries.coeff i C) (i : ℕ) (hi : i < k) :
    PowerSeries.coeff i (A*B) = PowerSeries.coeff i (A*C) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  refine sum_congr rfl fun j hj => ?_
  have he := mem_antidiagonal.mp hj
  rw [h _ (by omega)]

end BSV2.Poly

