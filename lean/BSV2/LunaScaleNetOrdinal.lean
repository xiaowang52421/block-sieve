import BSV2.LunaScaleNetMono

/-! Numerical form of the monomial network, independent of the coordinate axes. -/
namespace BSV2.RAM.Gen.ListedGrid
open Appendix.Gen.Emit SparseCount Tensor
noncomputable section

def ordinalWire {e : ℕ} (V r : ℕ) (j : Fin e) : Option (Fin V × Fin e) :=
  if hr : r < V then some (⟨r,hr⟩,j) else none

def ordinalMono (b e V a : ℕ) (w : Mem) (N : ℕ → Net (ZMod b) (Fin e) (Fin e)) :
    Net (ZMod b) (Fin V × Fin e) (Fin V × Fin e) :=
  (Net.collectFin (fun j : Fin V =>
    (N (a+j.val*stride e+1)).pre (ordinalWire V (w (a+j.val*stride e))))).post
    (fun p : Fin V × Fin e => ⟨p.1,p.2⟩)

variable {b e G : ℕ} {I : Fin G → Type} [∀ i, Fintype (I i)]

theorem size_ordinalMono (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (N : ℕ → Net (ZMod b) (Fin e) (Fin e)) :
    (ordinalMono b e (Fintype.card (Address I)) a w N).size = (monoNet b e C a w N).size := by
  simp only [ordinalMono,monoNet,Net.size_post,Net.size_collectFin,Net.size_pre,
    loc,Equiv.apply_symm_apply]

theorem run_ordinalMono (C : Radix.Letters I) (a : ℕ) (w : Mem)
    (N : ℕ → Net (ZMod b) (Fin e) (Fin e))
    (x : Fin (Fintype.card (Address I)) × Fin e → ZMod b) (y : Address I) (j : Fin e) :
    (ordinalMono b e (Fintype.card (Address I)) a w N).run x (Radix.code C y,j) =
      (monoNet b e C a w N).run (fun q => x (Radix.code C q.1,q.2)) (y,j) := by
  have hw (r : ℕ) :
      wires (ordinalWire (e:=e) (Fintype.card (Address I)) r) x =
        wires (wire C r) (fun q => x (Radix.code C q.1,q.2)) := by
    funext k
    by_cases hr : r < Fintype.card (Address I)
    · simp only [wires,ordinalWire,wire,hr,dite_true,read_some,Equiv.apply_symm_apply]
    · simp only [wires,ordinalWire,wire,hr,dite_false,read_zero]
  simp only [ordinalMono,monoNet,Net.run_post,Function.comp_apply,Net.run_collectFin,
    Net.run_pre,Equiv.symm_apply_apply]
  change (N (a+(Radix.code C y).val*stride e+1)).run
      (wires (ordinalWire (Fintype.card (Address I)) (w (a+(Radix.code C y).val*stride e))) x) j = _
  rw [hw]
  rfl

end
end BSV2.RAM.Gen.ListedGrid

