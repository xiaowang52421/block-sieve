import BSV2.RAMSheetPair

/-! Move entire sampled stacks across the pairing in one step. Only the adjoint flag changes. -/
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

theorem sum_mod_div {m n : ℕ} {R : Type} [AddCommMonoid R] (f : Fin m → Fin n → R) :
    (∑ i : Fin (m*n), f i.divNat i.modNat) = ∑ c, ∑ j, f j c := by
  rw [sum_comm,← Fintype.sum_prod_type' f]
  exact finProdFinEquiv.symm.sum_comp (fun p : Fin m × Fin n => f p.1 p.2)

omit [Fact (1<p^(d+1))] in
theorem pair_bands (X Y : Expanded z v) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (ravel X) (ravel Y) g l =
      ∑ r : Fin (aux z v), ∑ j : Fin (samples z v),
        BSV2.pairing (Slice.lane (X j) (digit r g) l) (Slice.lane (Y j) (digit r g) l) := by
  exact sum_mod_div (fun (j : Fin (samples z v)) (r : Fin (aux z v)) =>
    BSV2.pairing (Slice.lane (X j) (digit r g) l) (Slice.lane (Y j) (digit r g) l))

theorem expanded_pair (X Y : Expanded z v) (g : Fin v.groups) (l : Fin z.val.lanes) :
    blockPair (ravel (answers z {v.expand (aux z v) with adj:=true} X)) (ravel Y) g l =
    blockPair (ravel X) (ravel (answers z {v.expand (aux z v) with adj:=false} Y)) g l := by
  refine (pair_bands (z:=z) (v:=v) (answers z {v.expand (aux z v) with adj:=true} X) Y g l).trans <|
    Eq.trans ?_ (pair_bands (z:=z) (v:=v) X (answers z {v.expand (aux z v) with adj:=false} Y) g l).symm
  exact sum_congr rfl fun r _ => samples_pair (z:=z) (v:=v.expand (aux z v)) X Y (digit r g) l

end WideJob
end

end BSV2.RAM.Main.Job
