import BSV2.AppendixProductConstant
import BSV2.AppendixGridClockBatchPeak

/-! Monomial layers read their multiplication constants by target row.
Reversing the layer reverses the arrow, preserving the target used
for the lookup, and takes the transpose over the base ring. -/
namespace BSV2.Appendix.Product.Machine.Scale
open Finset RAM RAM.Expr RAM.Planes Tensor ShortCost
variable {b B L U l N n k a d p t u h r q w j i F G : ℕ}
  {m s v z : Mem} {P : Polynomial (ZMod b)}
variable {E X : Type} [CommRing E] [Algebra (ZMod b) E]
  {W : PowerVec (ZMod b) E U} {T : Mono X E} {C : X ≃ Fin N}
  {A : X × Fin U → V b L}


def src (T : Mono X E) (rev : Bool) : Equiv.Perm X :=
  if rev then Equiv.refl _ else T.perm.symm
def dst (T : Mono X E) (rev : Bool) : Equiv.Perm X :=
  if rev then T.perm.symm else Equiv.refl _

def row (x : X × Fin U → V b L) (i : X) (j : Fin U) := x (i,j)
def value (W : PowerVec (ZMod b) E U) (T : Mono X E) (rev : Bool)
    (x : X × Fin U → V b L) (i : X) (j : Fin U) (r : Fin L) :=
  (act W rev (T.scale i)).mulVec (lane (row x (src T rev i)) r) j
def action (W : PowerVec (ZMod b) E U) (T : Mono X E) (rev : Bool)
    (x : X × Fin U → V b L) (i : X × Fin U) : V b L :=
  value W T rev x ((dst T rev).symm i.1) i.2

theorem action_at (W : PowerVec (ZMod b) E U) (T : Mono X E) (rev : Bool)
    (x : X × Fin U → V b L) (i : X) :
    row (action W T rev x) (dst T rev i) = value W T rev x i := by
  funext j
  rw [row,action,Equiv.symm_apply_apply]

variable [Fintype X] [DecidableEq X]

def matrix (W : PowerVec (ZMod b) E U) (T : Mono X E) (rev : Bool) :=
  if rev then (W.expandMatrix T.op).transpose else W.expandMatrix T.op

theorem forward (W : PowerVec (ZMod b) E U) (T : Mono X E)
    (x : X × Fin U → ZMod b) (i : X × Fin U) :
    (matrix W T false).mulVec x i =
      (scalar W (T.scale i.1)).mulVec (fun j => x (T.perm.symm i.1,j)) i.2 := by
  change (W.expandMatrix T.op).mulVec x i=_
  rw [W.expanded_action,PowerVec.pack,Mono.evaluate]
  exact (W.rho_apply (T.scale i.1) _ i.2).symm

theorem reverse (W : PowerVec (ZMod b) E U) (T : Mono X E)
    (x : X × Fin U → ZMod b) (i : X × Fin U) :
    (matrix W T true).mulVec x i =
      (scalar W (T.scale (T.perm i.1))).transpose.mulVec
        (fun j => x (T.perm i.1,j)) i.2 := by
  change ((W.expandMatrix T.op).transpose).mulVec x i=_
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    sum_eq_single_of_mem (T.perm i.1) (mem_univ _)]
  · simp only [Matrix.transpose_apply,PowerVec.expandMatrix,Matrix.of_apply,Mono.op,ite_true,
      scalar,Matrix.mulVec,dotProduct]
  intro j _ hj
  apply sum_eq_zero
  intro k _
  simp only [Matrix.transpose_apply,PowerVec.expandMatrix,Matrix.of_apply,Mono.op,
    ite_eq_right (Ne.symm hj),W.rho_zero,zero_mul]

theorem action_eq (W : PowerVec (ZMod b) E U) (T : Mono X E) (rev : Bool)
    (x : X × Fin U → V b L) (r : Fin L) (i : X × Fin U) :
    action W T rev x i r=(matrix W T rev).mulVec (fun a => x a r) i := by
  cases rev
  · exact (forward W T (fun a => x a r) i).symm
  · exact (reverse W T (fun a => x a r) i).symm

end BSV2.Appendix.Product.Machine.Scale
