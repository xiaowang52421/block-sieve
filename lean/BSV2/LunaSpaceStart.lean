import BSV2.LunaSpaceMask
import BSV2.RAMWarmLoad

/-! Transport the initial layer support to the physical address order. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open BSV2.RAM
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]

def startSet (z : WideJob p d b) (rev : Bool) (j : ℕ) : Finset (AddressAt z) :=
  (z.val.support rev j).map (access z).toEmbedding

theorem startSet_thin (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    (startSet z rev j).card * 2^deficit (points z) j ≤ points z := by
  calc
    (startSet z rev j).card * 2^deficit (points z) j =
        (z.val.support rev j).card * 2^deficit (points z) j :=
      congrArg (fun k => k * _) (Finset.card_map (access z).toEmbedding)
    _ ≤ points z := by
      rw [number]
      exact (z.val.labels rev).thin z.val.P j

abbrev startChart (z : WideJob p d b) : Fin z.val.P.N ≃ Fin (points z) :=
  (access z).trans (code z)

theorem chart_access (z : WideJob p d b) :
    chart z = (access z).trans (code z) := rfl

theorem startSet_code (z : WideJob p d b) (rev : Bool) (j : ℕ) :
    (startSet z rev j).map (code z).toEmbedding =
      (z.val.support rev j).map (startChart z).toEmbedding := by
  exact Finset.map_map (access z).toEmbedding (code z).toEmbedding _

theorem startSet_iff (z : WideJob p d b) (rev : Bool) (j : ℕ) (i : Fin (points z)) :
    i ∈ (startSet z rev j).map (code z).toEmbedding ↔
      (startChart z).symm i ∈ z.val.support rev j := by
  rw [startSet_code]
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp h
    change (startChart z).symm ((startChart z) k) ∈ z.val.support rev j
    rw [Equiv.symm_apply_apply]
    exact hk
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,(startChart z).apply_symm_apply _⟩

theorem maskPlate_input (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    maskPlate false (startSet z false j) (input z false j A) = input z false j A := by
  classical
  funext g x l
  by_cases hx : x.1 ∈ startSet z false j
  · simp [maskPlate,maskKeep,hx]
  have hh : (access z).symm x.1 ∉ z.val.support false j := by
    intro h
    apply hx
    exact Finset.mem_map.mpr ⟨_,h,(access z).apply_symm_apply _⟩
  simp only [maskPlate,maskKeep,Bool.false_eq_true,ite_false,hx]
  simp only [input,sourceRows,RAM.Rows.relabel,RAM.Rows.clamp]
  split
  · next h => exact (Or.elim h (fun e => Bool.noConfusion e) hh).elim
  · rfl

end
end BSV2.RAM.Main.Job.WideJob

