import BSV2.LunaSectionGridSheetPair

/-! Transpose the ordered stack without interchanging sample indices. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request}

theorem sum_mod_div {m n : ℕ} {R : Type} [AddCommMonoid R] (f : Fin m → Fin n → R) :
    (∑ i : Fin (m*n), f i.divNat i.modNat) = ∑ c, ∑ j, f j c := by
  rw [sum_comm,← Fintype.sum_prod_type' f]
  exact finProdFinEquiv.symm.sum_comp (fun p : Fin m × Fin n => f p.1 p.2)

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
    Eq.trans ?_ (pair_bands (z:=z) (v:=v) X
      (answers z {v.expand (aux z v) with adj:=false} Y) g l).symm
  exact sum_congr rfl fun r _ => samples_pair (z:=z) (v:=v.expand (aux z v)) X Y (digit r g) l

end
end BSV2.RAM.GridRun.Job.WideJob