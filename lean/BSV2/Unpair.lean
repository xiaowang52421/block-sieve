import BSV2.ShearPair

/-! Recover the binary order transform, including odd numbers of digits.
A high digit set to one selects just one of the two repeated input halves. -/
namespace BSV2.Kernel
open Finset Matrix Appendix Tensor
variable {R : Type} [CommRing R] {α : ℝ} {u t j : ℕ}

def glue (t : ℕ) : Columns t Twin ≃ BoolGrid (t+t) :=
  (colPair (Fin 2) (Fin 2) t).trans (Fin.appendEquiv t t)

theorem power_split (t : ℕ) :
    power (cartesian (U R) (U R)) t = (power (U R) (t+t)).submatrix (glue t) (glue t) := by
  ext y x
  rw [submatrix_apply,power_apply,power_apply,Fin.prod_univ_add]
  change (∏ i, U R (y i).1 (x i).1 * U R (y i).2 (x i).2) =
    (∏ i, U R (Fin.append (fun k => (y k).1) (fun k => (y k).2) (Fin.castAdd t i))
       (Fin.append (fun k => (x k).1) (fun k => (x k).2) (Fin.castAdd t i))) *
    ∏ i, U R (Fin.append (fun k => (y k).1) (fun k => (y k).2) (Fin.natAdd t i))
       (Fin.append (fun k => (x k).1) (fun k => (x k).2) (Fin.natAdd t i))
  simp only [Fin.append_left,Fin.append_right,prod_mul_distrib]

theorem even_cost (h : Feasible (power (cartesian (U R) (U R)) t).mulVec u) :
    Feasible (power (U R) (t+t)).mulVec u := by
  have he : power (U R) (t+t) =
      (power (cartesian (U R) (U R)) t).submatrix (glue t).symm (glue t).symm := by
    rw [power_split]
    ext i k
    simp [submatrix_apply]
  rw [he]
  exact ((h.input (glue t)).post (glue t).symm).congr
    fun x y => congrFun (submatrix_mulVec_equiv _ x _ (glue t).symm).symm y

theorem remove_digit (h : Feasible (power (U R) (j+1)).mulVec u) :
    Feasible (power (U R) j).mulVec u := by
  let e : Fin 2 × BoolGrid j ≃ BoolGrid (j+1) := Fin.consEquiv (fun _ => Fin 2)
  apply ((h.input (fun x => (e.symm x).2)).post (fun y => e (1,y))).congr
  intro x y
  rw [power_entry,← Equiv.sum_comp e,Fintype.sum_prod_type,Fin.sum_univ_two,power_entry]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,Fin.prod_univ_succ]
  have hi (d : Fin 2) (x : BoolGrid j) : e (d,x) = Fin.cons (α:=fun _ => Fin 2) d x := rfl
  simp only [hi,Fin.cons_zero,Fin.cons_succ]
  simp [U]

theorem all_cost (h : Feasible (power (cartesian (U R) (U R)) ((j+1)/2)).mulVec u) :
    Feasible (power (U R) j).mulVec u := by
  have he := even_cost h
  rcases (show (j+1)/2+(j+1)/2 = j ∨ (j+1)/2+(j+1)/2 = j+1 by omega) with h|h
  · rwa [h] at he
  · rw [h] at he
    exact remove_digit he

theorem unpair (hα : 0 ≤ α) (h : Efficient α (cartesian (U R) (U R))) :
    Efficient α (U R) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C,by positivity,fun j => ?_⟩
  obtain ⟨u,hu,hv⟩ := h ((j+1)/2)
  refine ⟨u,all_cost hu,hv.trans ?_⟩
  rw [show Fintype.card Twin = 4 by simp [Twin],Fintype.card_fin]
  push_cast
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,show (2:ℝ)*C*2^j=C*2^(j+1) by ring]
  have h1 : 2*((j+1)/2) ≤ j+1 := by omega
  have h2 : (j+1)/2 ≤ j := by omega
  gcongr
  norm_num

theorem shear_eq (R : Type) [CommRing R] (j : ℕ) :
    (power (U R) j).mulVec = shearPower j := by
  funext x y
  simp only [power_entry,U,of_apply,Fintype.prod_ite_zero,prod_const_one,
    ite_mul,one_mul,zero_mul,shearPower]

end BSV2.Kernel
