import BSV2.AppendixProductConstant

/-! Fold and lift the Kronecker blocks in opposite directions. The
definitions depend only on the actual monic polynomial. -/
namespace BSV2.Appendix.Product.Machine.Freq
open Finset RAM RAM.Expr RAM.Planes
variable {b L B n c l i j k r t u p q d a N F H y w h : ℕ}
  {m s v z : Mem} {e f g : Expr} {x x' : V b L} {X Y : Grid (V b L)}
variable {Q U : ℕ}
open ShortCost
variable {ξ : ZMod b} {Z : Grid (V b L)}
variable {xs ys : Fin U → V b L} {zs : Fin (2*U) → V b L}
variable {C : Fin U → ZMod b}
open Monic
variable {P : Polynomial (ZMod b)}
variable {D : Fin U → ZMod b}
variable {E : Type} [CommRing E] [Algebra (ZMod b) E]
variable {W : PowerVec (ZMod b) E U}
variable {R : Type} [CommRing R]
variable {A D₁ : Plane Q U → V b L} {T : Plane (2*Q) U → V b L}
variable {Y₁ : Plane (2*(2*Q)) U → V b L}


def box (Q U : ℕ) : Plane (2*Q) (2*U) ≃ Fin (2*(2*U*Q)) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem box_apply (i : Plane (2*Q) (2*U)) :
    box Q U i=Kronecker.block i.1 i.2 := rfl

noncomputable def contract (P : Polynomial (ZMod b)) (x y : Plane Q U → V b L)
    (i : Plane (2*Q) U) := projectRow L P U (Kronecker.cell x y i.1) i.2

noncomputable def liftAll (P : Polynomial (ZMod b)) (w : Plane (2*Q) U → V b L)
    (j : Fin (2*(2*U*Q))) :=
  let i := (box Q U).symm j
  liftRow L P U (fun a => w (i.1,a)) i.2

theorem liftAll_apply (w : Plane (2*Q) U → V b L) (k : Fin (2*Q)) (j : Fin (2*U)) :
    liftAll P w (Kronecker.block k j)=liftRow L P U (fun a => w (k,a)) j := by
  change liftAll P w (box Q U (k,j))=_
  simp only [liftAll,Equiv.symm_apply_apply]

noncomputable def pull (P : Polynomial (ZMod b)) (x : Plane Q U → V b L)
    (w : Plane (2*Q) U → V b L) (i : Plane Q U) :=
  Product.adjoint (deposit Kronecker.flat x) (liftAll P w) (Kronecker.flat i)

noncomputable def result (P : Polynomial (ZMod b)) (x y : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) : Plane Q U → V b L :=
  PowerVec.crop (pull P (contract P x y) w)

theorem rows_pair (x y : Plane Q U → R) :
    pairing x y = ∑ i : Fin Q, pairing (fun j => x (i,j)) (fun j => y (i,j)) :=
  Fintype.sum_prod_type _

theorem contract_pair (P : Polynomial (ZMod b)) (x y : Plane Q U → V b L)
    (w : Plane (2*Q) U → V b L) :
    pairing (contract P x y) w = pairing (Kronecker.packed x y) (liftAll P w) := by
  have h : pairing (Kronecker.packed x y) (liftAll P w) =
      ∑ k : Fin (2*Q), pairing (Kronecker.cell x y k)
        (liftRow L P U (fun a => w (k,a))) := by
    unfold pairing
    rw [← Equiv.sum_comp (box Q U),Fintype.sum_prod_type]
    simp only [box_apply,liftAll_apply,Kronecker.cell]
  rw [h,rows_pair]
  exact sum_congr rfl (fun k _ => Monic.adjoint (spread L (reciprocal P U))
    (spread L (forward P U)) (fun a => w (k,a)) (Kronecker.cell x y k))

theorem pull_pair (P : Polynomial (ZMod b)) (x y : Plane Q U → V b L)
    (w : Plane (2*Q) U → V b L) : pairing y (pull P x w)=pairing (contract P x y) w := by
  rw [contract_pair,Kronecker.packed,adjoint_pair]
  exact (deposit_sum Kronecker.flat y
    (Product.adjoint (deposit Kronecker.flat x) (liftAll P w))).symm

theorem result_pair (P : Polynomial (ZMod b)) (x y z : Plane Q U → V b L)
    (w : Plane (2*(2*Q)) U → V b L) :
    pairing z (result P x y w) =
      pairing w (contract P (contract P x y) (PowerVec.prolong z)) := by
  rw [result,← PowerVec.extend_pair,pull_pair,pairing_swap]

end BSV2.Appendix.Product.Machine.Freq
