import BSV2.LunaSpaceVDensePhysical
import BSV2.AppendixGridAction

/-! The packed listing acts on the corresponding entries of the global matrix. -/
namespace BSV2.Appendix.Gen.Emit.Grid.Listed
open Tensor SparseCount _root_.BSV2.Row Coding RAM.Planes
noncomputable section
variable {b G L e : ℕ} {I : Fin G → Type}
  [∀ i, Fintype (I i)]
  (Q : Pairs I) (z : Tags Q)
  {E : Type} [CommRing E] [Algebra (ZMod b) E] (A : PowerVec (ZMod b) E e)
  {T : ShearTable (ZMod b) (dim Q z)}

theorem packed_forward_matrix (h : T.Good (shearPower (dim Q z)))
    (x : Cell I e → V b L) (j : Fin e) (l : Fin L) (r : Fin (2^dim Q z)) :
    (packedTable Q z T).toNet.run
      (fun s => x (SparseCount.decode Q z ((localCode Q z).symm s),j) l) r =
      (A.expandMatrix (product (pairFamily Q))).mulVec (fun a => x a l)
        (SparseCount.decode Q z ((localCode Q z).symm r),j) :=
  (packed_forward_answer Q z h (fun a => x (a,j)) l r).trans
    (upper_eq Q z A x ((localCode Q z).symm r) j l)

theorem packed_reverse_matrix (h : T.Good (shearPower (dim Q z)))
    (x : Cell I e → V b L) (j : Fin e) (l : Fin L) (r : Fin (2^dim Q z)) :
    (packedReverse Q z T).run
      (fun s => x (SparseCount.decode Q z ((localCode Q z).symm s),j) l) r =
      (A.expandMatrix (product (pairFamily Q))).transpose.mulVec (fun a => x a l)
        (SparseCount.decode Q z ((localCode Q z).symm r),j) :=
  (packed_reverse_answer Q z h (fun a => x (a,j)) l r).trans
    (lower_eq Q z A x ((localCode Q z).symm r) j l)

end
end BSV2.Appendix.Gen.Emit.Grid.Listed
