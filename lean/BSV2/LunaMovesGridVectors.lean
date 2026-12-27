import BSV2.LunaSectionGridSheetLayouts
import BSV2.RAMVanderEntries

/-! The packed physical rows are the vectors used by the geometric program. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open Appendix.Product.Machine (Vectors)
noncomputable section
variable {p d : ℕ} {b : Family p d}
variable {z : WideJob p d b} {v : Request} {J a : ℕ} {m : Mem}

def siteOf (z : WideJob p d b) (j : Fin (points z*rankAt z)) : Site z :=
  ((code z).symm j.divNat,j.modNat)

def vectors (D : Blocks z v J) : Hankel.Data (p^(d+1)) z.val.lanes J (volume z v) :=
  fun t w => D t w.divNat (siteOf z w.modNat)

theorem vector_at (D : Blocks z v J) (t : Fin J) (g : Fin v.groups)
    (x : AddressAt z) (k : Fin (rankAt z)) :
    vectors D t (digit g (digit (code z x) k)) = D t g (x,k) := by
  simp only [vectors,siteOf,(digit_split ..).1,(digit_split ..).2,Equiv.symm_apply_apply]

theorem vector_index (t : Fin J) (g : Fin v.groups) (j : Fin (points z))
    (k : Fin (rankAt z)) :
    a+t.val*volume z v + (digit g (digit j k)).val =
      startAt z v a t.val + g.val*(points z*rankAt z) + j.val*rankAt z+k.val := by
  simp only [digit,startAt,Nat.add_assoc]

theorem vector_memory (D : Blocks z v J) :
    Tray z v a D m ↔ Vectors m a (vectors D) := by
  constructor
  · intro H t w
    obtain ⟨g,j,rfl⟩ : ∃ g j, digit g j=w := ⟨_,_,digit_join w⟩
    obtain ⟨y,k,rfl⟩ : ∃ y k, digit y k=j := ⟨_,_,digit_join j⟩
    obtain ⟨x,rfl⟩ := (code z).surjective y
    rw [vector_at,vector_index (z:=z) (v:=v) (t:=t)]
    exact H t g x k
  intro H t g x k
  have h := H t (digit g (digit (code z x) k))
  rw [vector_at,vector_index (z:=z) (v:=v) (t:=t)] at h
  exact h

end
end BSV2.RAM.GridRun.Job.WideJob
