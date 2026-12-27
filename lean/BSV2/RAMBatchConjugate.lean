import BSV2.RAMBatchTransfer
import BSV2.AppendixScaleFactorySliceMath

/-! Conjugacy on every packed lane, for the matrix and its transpose. -/
namespace BSV2.RAM
open Appendix.Gen.Emit Planes
open Appendix.Product.Machine.Scale (Groups)
variable {I : Type} {b L k M N U T a : ℕ}
  {C : I ≃ Fin N} {e : Fin M ≃ I} {w : Mem}
  {S : Finset (Fin M)} {D : Rows b L k M U} {skip : Bool}

namespace Rows
open Matrix Finset
variable {A : Matrix (Fin M × Fin U) (Fin M × Fin U) (ZMod b)}
  {B : Matrix (I × Fin T) (I × Fin T) (ZMod b)}

def act (D : Rows b L k M U) (rev : Bool)
    (A : Matrix (Fin M × Fin U) (Fin M × Fin U) (ZMod b)) : Rows b L k M U :=
  fun i j l => (if rev then A.transpose else A).mulVec (fun x => D i x l) j

def wires (e : Fin M ≃ I) (h : U=T) : Fin M × Fin U ≃ I × Fin T :=
  Equiv.prodCongr e (finCongr h)

theorem rewired (h : U=T) (e : Fin M ≃ I) (D : Rows b L k M U)
    (i : Fin k) (j : Fin M × Fin U) : D.relabel e h i (wires e h j) = D i j := by
  subst T
  simp [wires,relabel]

theorem conjugate [Fintype I] (h : U=T) (rev : Bool)
    (q : ∀ x y, B (wires e h x) (wires e h y)=A x y) (D : Rows b L k M U)
    (i : Fin k) (j : I × Fin T) (l : Fin L) :
    (if rev then B.transpose else B).mulVec (fun r => D.relabel e h i r l) j =
      (D.act rev A).relabel e h i j l := by
  obtain ⟨x,rfl⟩ := (wires e h).surjective j
  rw [rewired,act,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,← Equiv.sum_comp (wires e h)]
  apply sum_congr rfl
  intro y _
  rw [rewired]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,transpose_apply,q]
end Rows

end BSV2.RAM
