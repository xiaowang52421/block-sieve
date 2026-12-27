import BSV2.LunaSectionGridSheetRavel
import BSV2.LunaSectionGridSheetApply

/-! Interpret the selected coefficient matrix in stacked blocks. -/
namespace BSV2.RAM.GridRun.Job.WideJob
open Wave Boundary Cost Planes Appendix.Gen.Emit Gen Finset RowMem
open BSV2.Appendix.Product.Machine.Scale.Compact.Chain.Factory (Slice)
noncomputable section
variable {p d : ℕ} {b : Family p d} [Fact p.Prime]
variable {z : WideJob p d b} {v : Request} {β i : ℕ}

private theorem sheet_equiv_mem {A B : Type} (C : A ≃ B) (S : Finset A) (y : B) :
    y ∈ S.map C.toEmbedding ↔ C.symm y ∈ S := by
  obtain ⟨x,rfl⟩ := C.surjective y
  rw [C.symm_apply_apply]
  exact Finset.mem_map' C.toEmbedding

omit [Fact p.Prime] in
theorem block_mix {K R : ℕ} (S : Finset (AddressAt z))
    (W : Fin (points z) → Fin K → Fin R → ZMod (p^(d+1))) (D : Blocks z v R)
    (k : Fin K) (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    blocksOf (Mixer.mix (S.map (code z).toEmbedding) W (asRows D)) k g x l =
      if x.1 ∈ S then ∑ r, W (code z x.1) k r * D r g x l else 0 := by
  unfold blocksOf
  rw [Mixer.at_lane]
  simp only [sheet_equiv_mem,Equiv.symm_apply_apply,asRows,(digit_split ..).1,(digit_split ..).2]

namespace AtScale

def receive (e : AtScale z v β i) (Y : Expanded z v) : Blocks z v (blockCount z v β) :=
  blocksOf (e.release (asRows (ravel Y)))

def sendRows (e : AtScale z v β i) (D : Blocks z v (blockCount z v β)) : Expanded z v :=
  layOut (blocksOf (e.injectRows (asRows D)))

theorem receive_at (e : AtScale z v β i) (Y : Expanded z v) (t : OutputAt z v β)
    (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    e.receive Y t g x l = if x.1 ∈ rowsAt z v β i then
      ∑ r, e.coefficientsAt (code z x.1) t r * ravel Y r g x l else 0 :=
  block_mix (rowsAt z v β i) e.coefficientsAt (ravel Y) t g x l

theorem send_at (e : AtScale z v β i) (D : Blocks z v (blockCount z v β))
    (r : Fin (columns z v)) (g : Fin v.groups) (x : Site z) (l : Fin z.val.lanes) :
    ravel (e.sendRows D) r g x l = if x.1 ∈ rowsAt z v β i then
      ∑ t, e.coefficientsAt (code z x.1) t r * D t g x l else 0 := by
  rw [sendRows,ravel_lay]
  exact block_mix (rowsAt z v β i) (fun j c k => e.coefficientsAt j k c) D r g x l

end AtScale
end
end BSV2.RAM.GridRun.Job.WideJob