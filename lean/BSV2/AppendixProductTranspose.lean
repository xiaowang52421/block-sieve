import BSV2.AppendixProductVectors
import BSV2.LocalKernel

/-! The adjoint in the second operand uses a reflected first operand,
one product at twice the length, and one contiguous output segment. -/
namespace BSV2.Appendix.Product
open Finset
variable {u n c k l t d i m w q r : ℕ}
variable {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
variable {p j a A : ℕ}

def flipped (i : Fin u) : Fin (2*u) := ⟨u-1-i.val,by omega⟩
def middle (i : Fin u) : Fin (2*(2*u)) := ⟨u-1+i.val,by omega⟩
def adjoint (x : Fin u → R) (y : Fin (2*u) → R) (j : Fin u) :=
  ∑ i : Fin u, x i*y (destination (i,j))

theorem adjoint_pair (x z : Fin u → R) (y : Fin (2*u) → R) :
    pairing (linearProduct u x z) y = pairing z (adjoint x y) := by
  unfold pairing linearProduct adjoint
  simp only [sum_mul,mul_sum,ite_mul,zero_mul]
  rw [sum_comm]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single_of_mem (destination (i,j)) (mem_univ _)]
  · rw [ite_eq_left (show i.val+j.val=(destination (i,j)).val by rfl)]
    ac_rfl
  intro k _ hk
  exact ite_eq_right (fun e => hk (Fin.ext e.symm))

theorem flipped_eq (x : Fin u → R) (i : Fin (2*u)) :
    deposit flipped x i = if hi : i.val<u then x ⟨u-1-i.val,by omega⟩ else 0 := by
  by_cases h : i.val<u
  · have he (j : Fin u) : flipped j = i ↔ j=(⟨u-1-i.val,by omega⟩ : Fin u) := by
      rw [Fin.ext_iff,Fin.ext_iff,flipped]
      dsimp only
      omega
    simp [deposit,he,h]
  have he (j : Fin u) : flipped j ≠ i := by
    rw [Ne,Fin.ext_iff,flipped]
    dsimp only
    omega
  simp [deposit,he,h]

theorem adjoint_eq (x : Fin u → R) (y : Fin (2*u) → R) (j : Fin u) :
    adjoint x y j = linearProduct (2*u) (deposit flipped x) y (middle j) := by
  have he : deposit id y=y := by funext i;simp [deposit]
  conv => rhs;arg 3;rw [← he]
  rw [Kronecker.deposited_product]
  refine sum_congr rfl fun i _ => ?_
  have he' (k : Fin (2*u)) : (flipped i).val+(id k).val=(middle j).val ↔
      k=destination (i,j) := by
    rw [Fin.ext_iff,flipped,middle,destination]
    dsimp only [id_eq]
    omega
  simp only [he']
  simp

theorem adjoint_lanes {b L : ℕ} (x : Fin u → RAM.Planes.V b L)
    (y : Fin (2*u) → RAM.Planes.V b L) (j : Fin u) (r : Fin L) :
    adjoint x y j r = adjoint (fun i => x i r) (fun i => y i r) j := by
  simp only [adjoint,RAM.Planes.V,Finset.sum_apply,Pi.mul_apply]


end BSV2.Appendix.Product
