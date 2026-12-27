import BSV2.GridRunRouted
import BSV2.LunaSpaceGridPassLayout

/-! Repack the physical layer into batches, padding the final batch. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine.Scale (Groups)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {β : ℕ}



def FitsTray (z : WideJob p d b) (v : Request) (β : ℕ) :=
  z.val.packs ≤ blockCount z v β * v.groups

theorem extent_eq (z : WideJob p d b) : extent z = z.val.layerSize :=
  (congrArg (fun r => z.val.packs*(points z*r)) (rank_shift z).symm).trans (full_size z)

theorem group_pos (z : WideJob p d b) {k : ℕ} (hk : 0<k) :
    0<groupCount z k :=
  Nat.pos_of_mul_pos_right (z.val.many.trans_le
    (chunk_cover _ (Nat.mul_pos hk ((shape b).pos z.val))))
theorem pack_bound (z : WideJob p d b) {k : ℕ} (hk : 0<k) :
    z.val.packs ≤ k * groupCount z k := by
  rw [packs,chunk_minimal _ _ ((shape b).pos _),Nat.mul_comm k,Nat.mul_assoc]
  exact chunk_cover _ (Nat.mul_pos hk ((shape b).pos _))

theorem FitsTray.cost (h : FitsTray z v β) :
    extent z ≤ cells z v (blockCount z v β) := Nat.mul_le_mul_right _ h

def pindex (h : FitsTray z v β) (j : Fin z.val.packs) : Fin (blockCount z v β*v.groups) :=
  j.castLE h

def stretch (β : ℕ) (v : Request) (D : Plate z) : BundleInput z v β :=
  fun t g => if h : (digit t g).val < z.val.packs then D ⟨_,h⟩ else 0

def shrink (h : FitsTray z v β) (D : BundleInput z v β) : Plate z :=
  fun j => D (pindex h j).divNat (pindex h j).modNat

theorem shrink_stretch (h : FitsTray z v β) (D : Plate z) : shrink h (stretch β v D) = D := by
  funext j
  unfold shrink stretch
  rw [digit_join,dite_eq_left (show (pindex h j).val<z.val.packs from j.isLt)]
  rfl

end
end BSV2.RAM.GridRun.Job.WideJob