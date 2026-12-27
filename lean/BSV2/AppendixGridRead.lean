import BSV2.AppendixGridAlphabet

/-! Frame rules and single-letter bounds. All initial parameter tables
are read-only and may be reused in any number of preprocessing calls. -/
namespace BSV2.Appendix.Gen.Emit.Grid
open RAM RAM.Tape RAM.Planes Tensor SparseCount Finset
variable {G n r i j k e b L B t d a u N : ℕ} {I : Fin G → Type}
variable [∀ i, Fintype (I i)]
  {D : Layout I} {h g v c : ℕ} {m s w : Mem}
  {C : Radix.Letters I} {Q : Pairs I}

theorem Directory.transfer (hd : Directory I m h c) (hw : ∀ j < c, w j = m j) :
    Directory I w h c := by
  have hh := hd.frame
  refine ⟨hh,fun i => (hw _ (by have := i.isLt;omega)).trans (hd.radix i),
    fun i => (hw _ (by have := i.isLt;omega)).trans (hd.stride i),?_⟩
  intro i
  unfold pointer
  rw [hw _ (by have := i.isLt;omega)]
  exact hd.room i

theorem Directory.entry_lt (hd : Directory I m h c)
    (C : Radix.Letters I) (i : Fin G) (x : I i) (f : Fin 3) :
    pointer m h i.val + 3*(C i x).val + f.val < c := by
  have := hd.room i
  have := (C i x).isLt
  have := f.isLt
  omega

theorem Axes.transfer (ha : Axes D m h g c) (hw : ∀ j < c, w j = m j) :
    Axes D w h g c := by
  have hh := ha.directory.frame
  have hg := ha.gates
  refine ⟨ha.directory.transfer hw,hg,fun i => ?_,?_⟩
  · rw [hw _ (by have := i.isLt;omega)]
    exact ha.enabled i
  intro i x f
  have hi := i.isLt
  rw [hw (g+i.val) (by omega)]
  have hp : pointer w h i.val = pointer m h i.val := hw _ (by omega)
  rw [hp,hw _ (ha.directory.entry_lt D.letters i x f)]
  exact ha.entry i x f

theorem Mask.transfer [∀ i, DecidableEq (I i)] (hm : Mask D m v c)
    (hw : ∀ j < c, w j = m j) : Mask D w v c := by
  refine ⟨hm.room,fun x => ?_⟩
  have hi : D.siteKey x < total I := Fin.isLt _
  rw [hw _ (by have := hm.room;omega)]
  exact hm.atSite x

theorem label_bound (C : Radix.Letters I) (Q : Pairs I) (i : Fin G)
    (x : I i) (f : Fin 3) :
    label C Q i x f ≤ Radix.sizes I i := by
  have h : 1 ≤ Radix.sizes I i := Nat.zero_lt_of_lt (C i x).isLt
  have he := (Q i).dim_le ((Q i).split x).1
  fin_cases f
  · exact (C i (Tensor.lower (Q i) x)).isLt.le
  · exact he.trans h
  · have hv : ((Q i).split x).2.val < 2 :=
      ((Q i).split x).2.isLt.trans_le (by
        simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) he)
    exact (show ((Q i).split x).2.val ≤ 1 by omega).trans h

theorem address_bounds (x : Address I)
    (hN : total I ≤ B) (i : Fin G) : Radix.sizes I i ≤ B ∧
      0 < Radix.weight (Radix.sizes I) i ∧ Radix.weight (Radix.sizes I) i ≤ B := by
  have hp : 0 < ∏ i, Radix.sizes I i := prod_pos (fun i _ =>
    Fintype.card_pos_iff.mpr ⟨x i⟩)
  have hs := Radix.active hp i
  have hw := Radix.weight_pos hp i
  have hb := (Radix.weight_le hp i).trans ((Radix.size_eq I).le.trans hN)
  exact ⟨(Nat.le_mul_of_pos_left _ hw).trans hb,hw,(Nat.le_mul_of_pos_right _ hs).trans hb⟩

end BSV2.Appendix.Gen.Emit.Grid
