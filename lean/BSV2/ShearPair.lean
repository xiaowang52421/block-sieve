import BSV2.TernaryPivot

/-! Pair two binary dimensions to amortize the idle coordinate of the
three-wire certificate without losing a constant in the exponential base. -/
namespace BSV2.Kernel
open Finset Matrix Appendix
variable {R : Type} [CommRing R] {α : ℝ}

abbrev Twin := Fin 2 × Fin 2
def U (R : Type) [CommRing R] := Matrix.of (fun i j : Fin 2 => if i ≤ j then (1:R) else 0)

theorem pair_of_three (hα : 0 ≤ α)
    (h : Efficient α (elementary (0:Fin 3) 1 (1:R))) (j i : Twin) (hne : j ≠ i) :
    Efficient α (elementary j i (1:R)) := by
  let e : Twin ≃ Option (Fin 3) := Fintype.equivOfCardEq (by simp [Twin])
  have he : e j ≠ e i := e.injective.ne hne
  have hg := relocate (add_wire hα h) (by decide) he
  exact rename_shear hg e rfl rfl

theorem first_wire (R : Type) [CommRing R] :
    cartesian (U R) (1:Matrix (Fin 2) (Fin 2) R) =
      elementary ((0,0):Twin) (1,0) 1 * elementary (0,1) (1,1) 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [cartesian,of_apply,U,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_two,elementary,Prod.mk.injEq]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> norm_num

theorem twinned (hα : 0 ≤ α)
    (h : Efficient α (elementary (0:Fin 3) 1 (1:R))) :
    Efficient α (cartesian (U R) (U R)) := by
  have hx : Efficient α (cartesian (U R) (1 : Matrix (Fin 2) (Fin 2) R)) := by
    rw [first_wire]
    exact (pair_of_three hα h _ _ (by decide)).mul (pair_of_three hα h _ _ (by decide))
  have hy : Efficient α (cartesian (1 : Matrix (Fin 2) (Fin 2) R) (U R)) := by
    have he : cartesian (1 : Matrix (Fin 2) (Fin 2) R) (U R) =
        (cartesian (U R) (1 : Matrix (Fin 2) (Fin 2) R)).submatrix
          (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
      ext i j
      exact mul_comm _ _
    rw [he]
    exact hx.reindex _ _
  have he := hx.mul hy
  rwa [cartesian_mul,mul_one,one_mul] at he

end BSV2.Kernel
