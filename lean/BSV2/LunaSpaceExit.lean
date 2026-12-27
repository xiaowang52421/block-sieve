import BSV2.LunaEdgesPlateExit
import BSV2.LunaSectionMatrix
import BSV2.LunaSpaceStart

/-! The full generated action and the reverse output projection. -/
namespace BSV2.RAM.Main.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen
open Recovery (block gap)
open BSV2.RAM
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
open Finset
noncomputable section
variable {p d b : ℕ} [hp : Fact p.Prime]

theorem matrixPlate_full [Fact (1<p^(d+1))] (z : WideJob p d b)
    (rev : Bool) (j : ℕ) (A : z.val.StripeRow) :
    matrixPlate z (intervalAction z rev 0 (2*clockAt z)) (input z rev j A) =
      output z rev j A := by
  rw [intervalAction_full]
  exact global_eq z rev j A

theorem startSet_access_iff (z : WideJob p d b) (rev : Bool) (j : ℕ)
    (x : AddressAt z) :
    x ∈ startSet z rev j ↔ (access z).symm x ∈ z.val.support rev j := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    have he' : (access z) i = x := he
    rw [← he',Equiv.symm_apply_apply]
    exact hi
  · intro h
    exact Finset.mem_map.mpr ⟨_,h,(access z).apply_symm_apply _⟩

theorem maskPlate_output_rows (z : WideJob p d b) (rev : Bool) (j : ℕ)
    (A : z.val.StripeRow) :
    maskPlate false (startSet z rev j) (output z rev j A) =
      (((z.val.resultRows rev j A).clamp false (z.val.support rev j)).relabel
        (access z) (rank_shift z)) := by
  classical
  funext g x l
  by_cases hx : x.1 ∈ startSet z rev j
  · have hh : allows false (z.val.support rev j) ((access z).symm x.1) :=
      Or.inr ((startSet_access_iff z rev j x.1).mp hx)
    simp only [maskPlate,maskKeep,Bool.false_eq_true,ite_false,hx,ite_true,output,
      RAM.Rows.relabel,RAM.Rows.clamp]
    split
    · rfl
    · next h => exact (h hh).elim
  · have hh : ¬ allows false (z.val.support rev j) ((access z).symm x.1) := by
      intro h
      exact hx ((startSet_access_iff z rev j x.1).mpr
        (Or.elim h (fun e => Bool.noConfusion e) id))
    simp only [maskPlate,maskKeep,Bool.false_eq_true,ite_false,hx,output,
      RAM.Rows.relabel,RAM.Rows.clamp]
    split
    · next h => exact (hh h).elim
    · rfl

theorem maskPlate_output_reverse (z : WideJob p d b) (j : ℕ) (A : z.val.StripeRow) :
    maskPlate false (startSet z true j) (output z true j A) =
      (z.val.rolled (z.val.applyRow true j A)).relabel (access z) (rank_shift z) := by
  exact (maskPlate_output_rows z true j A).trans
    (congrArg (fun D => D.relabel (access z) (rank_shift z))
      (result_exact z.val true j A))

end
end BSV2.RAM.Main.Job.WideJob

