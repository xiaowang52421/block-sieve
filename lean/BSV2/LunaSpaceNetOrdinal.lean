import BSV2.LunaSelectNetParallel

/-! Replicate the dispatched physical circuit using only ordinal addresses. -/
namespace BSV2.Appendix.Gen.Emit.Grid.LedgerView
open RAM Tensor SparseCount Coding BSV2.Appendix.Gen
noncomputable section

def ordinalPages (b v K e V : ℕ) (m : Mem) (t o : ℕ) :
    Net (ZMod b) (Fin V × Fin e) (Fin V × Fin e) :=
  let p := dispatchNet b v K V V m t o
  let q (j : Fin e) : Net (ZMod b) (Fin V × Fin e) (Fin V) :=
    p.pre (fun i => some (i,j))
  (Net.collectFin (A:=fun _ => Fin V) q).post (fun i => (⟨i.2,i.1⟩ : Σ _ : Fin e, Fin V))

theorem size_ordinalPages (b v K e V : ℕ) (m : Mem) (t o : ℕ) :
    (ordinalPages b v K e V m t o).size = e*(dispatchNet b v K V V m t o).size := by
  unfold ordinalPages
  rw [Net.size_post,Net.size_collectFin]
  simp only [Net.size_pre,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
  rfl

variable {b v K e G t o : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]
  [∀ i, DecidableEq (I i)]

omit [∀ i, DecidableEq (I i)] in
theorem ordinalPages_size (C : Radix.Letters I) {V : ℕ} (h : V=total I) (m : Mem) :
    (ordinalPages b v K e V m t o).size = (parallelNet b v K e C m t o).size := by
  subst V
  rw [size_ordinalPages,size_parallelNet]

omit [∀ i, DecidableEq (I i)] in
theorem ordinalPages_run (C : Radix.Letters I) (m : Mem)
    (x : Fin (total I) × Fin e → ZMod b) (y : Address I) (j : Fin e) :
    (ordinalPages b v K e (total I) m t o).run x (Radix.code C y,j) =
      (parallelNet b v K e C m t o).run (fun q => x (Radix.code C q.1,q.2)) (y,j) := by
  simp only [ordinalPages,parallelNet,Net.run_post,Function.comp_apply,Net.run_collectFin,Net.run_pre]
  congr 1
  funext i
  simp only [wires,read,Option.elim_some,Equiv.apply_symm_apply]

omit [∀ i, DecidableEq (I i)] in
theorem ordinalPages_run_cast (C : Radix.Letters I) {V : ℕ} (h : V=total I) (m : Mem)
    (x : Fin V × Fin e → ZMod b) (y : Address I) (j : Fin e) :
    (ordinalPages b v K e V m t o).run x (Fin.cast h.symm (Radix.code C y),j) =
      (parallelNet b v K e C m t o).run
        (fun q => x (Fin.cast h.symm (Radix.code C q.1),q.2)) (y,j) := by
  subst V
  exact ordinalPages_run C m x y j

end
end BSV2.Appendix.Gen.Emit.Grid.LedgerView
