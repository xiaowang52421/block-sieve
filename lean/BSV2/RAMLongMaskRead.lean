import BSV2.RAMLongLabels
import BSV2.RAMWorkMark

/-! Read the appropriate A or C column, recover the high label digit
and the physical column, and divert other levels to the end sentinel. -/
namespace BSV2.RAM.Main.Job
open Wave Boundary Cost Planes Appendix.Gen.Emit
open Recovery (block gap)
open Finset
variable {p d b : ℕ} [hp : Fact p.Prime] {x : Job p d b}
variable {X Y : Type} {Γ : Frame X} {Δ : Frame Y} {f : X → Job p d b} {g : Y → X}

noncomputable section
variable {j i : X → ℕ} {m : Mem}

theorem label_pos (rev : Bool) : Frozen (frame p d b) (fun x => x.tagAt rev) := by
  cases rev
  · exact labelsA
  exact labelsC

theorem tags_at (rev : Bool) (h : Region x.n 10 x.m m) :
    Recovery.Tags m x.n (x.tagAt rev) (x.labels rev).label := by
  obtain ⟨_,hk⟩ := h
  cases rev
  · exact ArrayAt.left (x.prior.toStock.first x.space) hk
      (x.beforeA.trans (Recovery.block_mono _ (by decide)))
  exact ArrayAt.left (x.prior.toStock.last x.space) hk x.tag_end

theorem key_fast (rev : Bool) (t : Live (frame p d b) Γ f)
    (hj : Quick Γ j) (hi : Quick Γ i) (he : ∀ z, i z<(f z).n.sqrt)
    (h : ∀ z, Region (f z).n 10 (f z).m (Γ.mem z)) :
    Quick Γ (fun z => (f z).markIndex rev (j z) (i z)) := by
  have w := shape.scope t
  have k := w.readLabel (i:=fun z => ⟨i z,he z⟩) (A:=fun z => (f z).labels rev)
    (label_pos rev t) (fun z => tags_at rev (h z)) hi
  have hs := fun z => (f z).space.labels.posS
  have v := ((k.rem w.resolution.num hs).quot w.rank.num.thirds
    (fun z => third_pos (f z).P.rankPos)).quot w.rows.num.thirds
    (fun z => third_pos (f z).P.lanesPos)
  exact ((k.quot w.resolution.num hs).equal hj).choose v w.cols.num

theorem cutoff_limit {j n : ℕ} (hn : 0<n) (hj : j < H n+3) :
    2^(j+1) ≤ 16*n.sqrt := by
  have hh := H_pos n
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : j+1 ≤ 4+(H n-1)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (sqrt_lower hn)

theorem cutoff_fast (t : Live (frame p d b) Γ f) (hj : Frozen Γ j)
    (he : ∀ z, j z < H (f z).n+3) :
    Frozen Γ (fun z => prefixLength (f z).n (j z)) := by
  have h := ((Bound.const 16).mul (shape.root t).wide).mono
    (fun z => cutoff_limit (f z).space.labels.posN (he z))
  intro Y Δ g v
  exact (shape.root (t.trans v)).min (((hj v).add (.const 1)).twoPow (v.wide h))

end

end BSV2.RAM.Main.Job
