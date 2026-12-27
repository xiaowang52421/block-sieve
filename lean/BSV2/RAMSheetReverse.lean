import BSV2.RAMSheetDual

/-! The reverse cascade acts by the transposed transform after masking, over the original composite modulus. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}
open Gen
noncomputable section
open Appendix.Product.Machine.Scale (Groups)
open Appendix.Product.Machine.Scale.Compact.Chain.Factory
namespace WideJob
variable {u : X → WideJob p d b} {j a r : X → ℕ}
  {A : ∀ i, (u i).val.StripeRow}
open Grid.Clock.Mirror (weights)
open SparseCount (chunk)
variable {F : Provider (p^(d+1))} {c h : ℕ}
open SparseCount (assigned validScales mem_validScales validScale_length active)
open Gen.Slots
variable [Fact (1<p^(d+1))]

open RowMem
variable {z : WideJob p d b} {v : Request} {β i J : ℕ}
  {m : Mem} {a : ℕ}
variable {g : Fin v.groups} {l : Fin z.val.lanes}

omit [Fact (1<p^(d+1))] in
theorem block_ext (X : Blocks z v J) (Z : Fin J → Site z → ZMod (p^(d+1)))
    (g : Fin v.groups) (l : Fin z.val.lanes)
    (h : ∀ Y, blockPair X Y g l =
      ∑ t, BSV2.pairing (Z t) (Slice.lane (Y t) g l)) (t : Fin J) :
    Slice.lane (X t) g l = Z t := by
  have eq : (fun u : Fin J × Site z => X u.1 g u.2 l) = (fun u => Z u.1 u.2) := by
    apply BSV2.pairing_ext
    intro a
    rw [BSV2.pairing_swap,BSV2.pairing_swap a]
    unfold BSV2.pairing
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact h (fun j _ x _ => a (j,x))
  exact funext fun x => congrFun eq (t,x)

theorem AtScale.back_lane (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (t : OutputAt z v β) (g : Fin v.groups) (l : Fin z.val.lanes) :
    Slice.lane (e.back D t) g l =
      (action z v).transpose.mulVec (Row.pick (targets z v β i) (Slice.lane (D t) g l)) := by
  refine block_ext (e.back D) (fun j => (action z v).transpose.mulVec
    (Row.pick (targets z v β i) (Slice.lane (D j) g l))) g l ?_ t
  intro Y
  rw [e.dual]
  refine sum_congr rfl fun j _ => ?_
  exact (congrArg (BSV2.pairing (Slice.lane (D j) g l)) (e.front_lane Y j g l)).trans
    ((Row.transpose_pair (action z v)
      (Row.pick (targets z v β i) (Slice.lane (D j) g l)) (Slice.lane (Y j) g l)).trans
      (Row.pick_pair (targets z v β i) _ _)).symm

end WideJob
end

end BSV2.RAM.Main.Job
